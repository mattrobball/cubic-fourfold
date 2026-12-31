module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Sites.Big.Module

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

namespace HodgeAtoms.Stack

universe u

/-- When chart maps are replaced by equal ones, the three restrictions over the
identity on the test scheme agree with transport of the transition morphism. -/
public theorem bigSectionsRestrict_chart_transition
    {T U V : Scheme.{u}} {a q' : T ⟶ U} {b g : U ⟶ V} {c q : T ⟶ V}
    (M : V.Modules) (N : U.Modules) (τ : (pullback b).obj M ⟶ N)
    (e' : Over.mk q' ⟶ Over.mk a) (δ : Over.mk (a ≫ b) ⟶ Over.mk c)
    (e : Over.mk q ⟶ Over.mk c)
    (he' : e'.left = 𝟙 T) (hδ : δ.left = 𝟙 T) (he : e.left = 𝟙 T)
    (hb : b = g) (hq : q' ≫ g = q) (s : Γ((pullback c).obj M, ⊤)) :
    bigSectionsRestrict N e'
      (((pullback a).map τ).app ⊤
        (((pullbackComp a b).inv.app M).app ⊤ (bigSectionsRestrict M δ s))) =
    ((pullback q').map ((pullbackCongr hb.symm).hom.app M ≫ τ)).app ⊤
      (((pullbackComp q' g).inv.app M).app ⊤
        (((pullbackCongr hq.symm).hom.app M).app ⊤ (bigSectionsRestrict M e s))) := by
  have ha : a = q' := (Category.id_comp a).symm.trans
    ((congrArg (fun k : T ⟶ T => k ≫ a) he'.symm).trans (Over.w e'))
  have hc : c = q := (Category.id_comp c).symm.trans
    ((congrArg (fun k : T ⟶ T => k ≫ c) he.symm).trans (Over.w e))
  subst a c g q
  have h₁ : e' = 𝟙 _ := Over.OverMorphism.ext he'
  have h₂ : δ = 𝟙 _ := Over.OverMorphism.ext hδ
  have h₃ : e = 𝟙 _ := Over.OverMorphism.ext he
  rw [h₁, h₂, h₃, bigSectionsRestrict_id, bigSectionsRestrict_id]
  change _ = ((pullback q').map (𝟙 _ ≫ τ)).app ⊤
    (((pullbackComp q' b).inv.app M).app ⊤ s)
  rw [Category.id_comp]

end HodgeAtoms.Stack
