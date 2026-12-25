import Mathlib

namespace PowerSetSource

abbrev Domain := Set (Fin 5)

#check OrderHom.map_lfp
#check OrderHom.lfp_le_fixed
#check OrderHom.map_gfp
#check OrderHom.le_gfp

end PowerSetSource
