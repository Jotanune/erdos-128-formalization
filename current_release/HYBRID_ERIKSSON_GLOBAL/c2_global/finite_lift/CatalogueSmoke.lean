import ExecutableCatalogue243

namespace HybridFiniteLift.Catalogue

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def replayRepresentative (j : Fin 410) : Bool :=
  classify (representative j) == j

#guard (List.ofFn replayRepresentative).all id
#eval (List.ofFn replayRepresentative).all id

end HybridFiniteLift.Catalogue
