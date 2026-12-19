/* Compiled after argument_payload.c in the same translation unit. */
extern PyObject *client_args_before_drop(PyObject *, PyObject *);
extern PyObject *client_args_after_drop(PyObject *, PyObject *);

static PyObject *saved;
static int visits;

/* An independent slot supplies a second owner exactly once. Neither
   the global reference nor the updated field can create a cycle. */
static void rescue_once(PyObject *self)
{
    argument_payload_finalize(self);
    if (++visits == 1) {
        saved = Py_NewRef(self);
    }
}

#define PAYLOAD_TYPE(name, final) {                     \
    PyVarObject_HEAD_INIT(NULL, 0)                      \
    .tp_name = name,                                    \
    .tp_basicsize = sizeof(ArgumentPayload),            \
    .tp_dealloc = argument_payload_dealloc,             \
    .tp_flags = Py_TPFLAGS_DEFAULT,                     \
    .tp_finalize = final,                               \
}

static PyTypeObject direct_type =
    PAYLOAD_TYPE("snakeeyes.DirectPayload", argument_payload_finalize);
static PyTypeObject rescue_type =
    PAYLOAD_TYPE("snakeeyes.RescuePayload", rescue_once);

static PyObject *single_tuple(void)
{
    PyObject *item = PyObject_CallNoArgs((PyObject *)&PyBaseObject_Type);
    if (item == NULL) {
        return NULL;
    }
    PyObject *tuple = PyTuple_Pack(1, item);
    Py_DECREF(item);
    return tuple;
}

static int run(int early, int copies, int rescue)
{
    int ok = 0;
    PyObject *owner = NULL, *empty = NULL, *target = NULL, *spare = NULL;
    PyObject *old = NULL, *issued = NULL, *current = NULL;
    visits = 0;

    owner = PyObject_CallNoArgs(PyExc_Exception);
    if (!owner || !(empty = PyException_GetArgs(owner)) ||
        !(target = single_tuple()) || !(spare = single_tuple()) ||
        PyObject_SetAttrString(owner, "spare", spare) < 0 ||
        !(old = PyTuple_New(copies))) {
        goto done;
    }
    Py_ssize_t owners = Py_REFCNT(owner);
    Py_ssize_t targets = Py_REFCNT(target);
    Py_ssize_t spares = Py_REFCNT(spare);
    PyTypeObject *type = rescue ? &rescue_type : &direct_type;
    ArgumentPayload *p = PyObject_New(ArgumentPayload, type);
    if (!p) {
        goto done;
    }
    p->owner = Py_NewRef(owner);
    p->target = Py_NewRef(target);
    p->spare = Py_NewRef(spare);
    PyTuple_SET_ITEM(old, 0, (PyObject *)p);
    if (copies == 2) {
        PyTuple_SET_ITEM(old, 1, Py_NewRef(p));
    }

    /* Installing the old tuple makes a short-lived back edge through
       owner. The exact client replaces it before its last drop. */
    PyException_SetArgs(owner, old);
    Py_CLEAR(old);
    issued = early ? client_args_before_drop(owner, target)
                   : client_args_after_drop(owner, target);
    current = PyException_GetArgs(owner);
    if (issued != (early ? target : spare) || current != spare ||
        PyErr_Occurred()) {
        goto done;
    }
    Py_CLEAR(current);
    if (rescue) {
        /* Negative return from CallFinalizerFromDealloc leaves every
           field live. A second explicit release can now finish. */
        if (!saved || visits != 1 || Py_REFCNT(saved) != 1 ||
            Py_REFCNT(owner) != owners + 1 ||
            Py_REFCNT(target) != targets + early + 1 ||
            Py_REFCNT(spare) != spares + 1 + !early + 1) {
            goto done;
        }
        Py_CLEAR(saved);
        if (visits != 2) {
            goto done;
        }
    }
    if (saved || Py_REFCNT(owner) != owners ||
        Py_REFCNT(target) != targets + early ||
        Py_REFCNT(spare) != spares + 1 + !early) {
        goto done;
    }
    Py_CLEAR(issued);
    PyException_SetArgs(owner, empty);
    ok = Py_REFCNT(target) == targets && Py_REFCNT(spare) == spares;

done:
    /* Break the edge even on a failed assertion before relinquishing
       any caller-owned occurrence. No payload escapes this run. */
    if (owner && empty) {
        PyException_SetArgs(owner, empty);
    }
    Py_XDECREF(current);
    Py_XDECREF(issued);
    Py_XDECREF(old);
    Py_CLEAR(saved);
    Py_XDECREF(empty);
    Py_XDECREF(owner);
    Py_XDECREF(target);
    Py_XDECREF(spare);
    if (PyErr_Occurred()) {
        PyErr_Print();
        return 0;
    }
    return ok;
}

int main(void)
{
    Py_Initialize();
    int ok = PyType_Ready(&direct_type) == 0 && PyType_Ready(&rescue_type) == 0;
    for (int early = 0; ok && early < 2; ++early) {
        for (int copies = 1; ok && copies <= 2; ++copies) {
            for (int rescue = 0; ok && rescue < 2; ++rescue) {
                ok = run(early, copies, rescue);
                if (!ok) {
                    fprintf(stderr, "payload test failed early=%d copies=%d rescue=%d\n",
                            early, copies, rescue);
                }
            }
        }
    }
    if (PyErr_Occurred()) {
        PyErr_Print();
        ok = 0;
    }
    return Py_FinalizeEx() < 0 || !ok;
}
