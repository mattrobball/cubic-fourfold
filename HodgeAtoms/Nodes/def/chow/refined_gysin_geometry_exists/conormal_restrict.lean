module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Sites.Big.Sheaf.Pullback
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.dm_conormal_base_change_iso.affine_flat

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme.Modules

namespace HodgeAtoms.Stack

universe u

/-- The transition on big sections induced by a map out of a pullback commutes
with restriction, allowing either choice of the composite structure maps. -/
public theorem bigSectionsRestrict_transition_map
    {U V T S : Scheme.{u}} {a : T ⟶ U} {b : S ⟶ U} {c : T ⟶ V} {d : S ⟶ V}
    (g : U ⟶ V) {M : V.Modules} {N : U.Modules} (τ : (pullback g).obj M ⟶ N)
    (f : Over.mk a ⟶ Over.mk b) (h : Over.mk c ⟶ Over.mk d)
    (hf : h.left = f.left) (ha : c = a ≫ g) (hb : d = b ≫ g)
    (s : Γ((pullback d).obj M, ⊤)) :
    bigSectionsRestrict N f
      (((pullback b).map τ).app ⊤ (((pullbackComp b g).inv.app M).app ⊤
        (((pullbackCongr hb).hom.app M).app ⊤ s))) =
    ((pullback a).map τ).app ⊤ (((pullbackComp a g).inv.app M).app ⊤
      (((pullbackCongr ha).hom.app M).app ⊤ (bigSectionsRestrict M h s))) := by
  subst c d
  have he : h = (Over.map g).map f := Over.OverMorphism.ext hf
  subst h
  refine (bigSectionsRestrict_map τ f _).trans ?_
  have hh := bigSectionsPullbackEquiv_bigSectionsRestrict g M f s
  rw [bigSectionsPullbackEquiv_apply, bigSectionsPullbackEquiv_apply] at hh
  exact congrArg (((pullback a).map τ).app ⊤) hh.symm

end HodgeAtoms.Stack
