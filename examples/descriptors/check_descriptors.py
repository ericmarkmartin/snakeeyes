import ctypes as c
import gc
import sys
import weakref

lib = c.PyDLL(sys.argv[1])
obj, ptr = c.py_object, c.c_void_p


def fn(name, restype, *args):
    f = getattr(lib, name)
    f.restype, f.argtypes = restype, args
    return f


def raises(exc, f, *args):
    try:
        f(*args)
    except exc:
        return
    raise AssertionError(f"expected {exc.__name__}")


method = fn("client_method", obj, obj, ptr)
cls_method = fn("client_class", obj, obj, ptr)
member = fn("client_member", obj, obj, ptr)
getset = fn("client_getset", obj, obj, ptr)
wrapper = fn("client_wrapper", obj, obj, obj)
m = fn("inspect_method", ptr, c.c_uint)
field = fn("inspect_member", ptr, c.c_uint)
prop = fn("inspect_getset", ptr, c.c_uint)
Item = fn("inspect_type", obj)()


class Sub(Item):
    pass


item, arg = Sub(), object()
Item.echo = method(Item, m(0))
assert Item.echo.__objclass__ is Item and Item.echo.__name__ == "echo"
assert Item.echo(item, arg) is item.echo(arg) is arg
assert item.echo.__self__ is item
assert Item.echo.__get__(None, Sub) is Item.echo
item.__dict__["echo"] = arg
assert item.echo is arg
raises(TypeError, Item.echo.__get__, arg, object)

Item.who = cls_method(Item, m(1))
assert Item.who() is Item and Sub.who() is Sub and item.who() is Sub
who = Item.__dict__["who"]
assert who.__get__(arg, Sub)() is Sub
raises(TypeError, who.__get__, None, str)
Item.definer = method(Item, m(4))
assert item.definer(key=arg) is Item

raises(SystemError, method, Item, m(2))
bad = cls_method(Item, m(2))
raises(SystemError, bad.__get__, None, Item)
raises(UnicodeDecodeError, method, Item, m(3))
raises(SystemError, member, Item, field(1))

Item.n = member(Item, field(0))
Item.tag = getset(Item, prop(0))
Item.sink = getset(Item, prop(1))
item.__dict__.update(n=77, tag=88, sink=99)
assert item.tag == 19
raises(AttributeError, setattr, item, "tag", arg)
raises(AttributeError, getattr, item, "sink")
raises(TypeError, Item.tag.__get__, arg, object)
raises(TypeError, Item.sink.__set__, arg, 1)
events = []


def audit(event, args):
    if event == "object.__getattr__" and args[0] is item and args[1] == "n":
        events.append(args[1])
        if len(events) == 3:
            raise PermissionError("audit denied the read")


sys.addaudithook(audit)
item.sink = 7
assert item.n == 7
del item.sink
assert item.n == 19
item.n = 42
raises(PermissionError, getattr, item, "n")
assert item.n == 42 and events == ["n"] * 4

add = wrapper(int.__add__, 10)
assert add(2) == 12 and add.__self__ == 10
other = Sub()
ref = weakref.ref(other)
bound = wrapper(object.__repr__, other)
del other
gc.collect()
assert ref() is bound.__self__
del bound
gc.collect()
assert ref() is None
