import HCSixCore
namespace HybridFiniteLift.HC
set_option maxRecDepth 100000
def owner (code : Nat) : Nat := if code=21812 then 18 else if code=22528 then 19 else if code=22529 then 20 else if code=22564 then 21 else if code=23184 then 23 else if code=25216 then 26 else if code=25264 then 27 else if code=26696 then 33 else if code=26752 then 34 else 38
def automorphismLists : Array (List (Fin 720)) := #[[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[0,126,289,385],[0,7,120,127],[0,7,120,127],[0,127],[],[0,127],[],[],[0,26],[0,26],[],[],[],[],[],[0,122],[0,6],[],[],[]]
def own (i : Nat) : List (Fin 720) := automorphismLists.getD i []
end HybridFiniteLift.HC
