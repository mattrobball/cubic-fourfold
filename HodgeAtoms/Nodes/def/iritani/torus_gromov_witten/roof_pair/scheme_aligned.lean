module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.evaluation_aligned
public import HodgeAtoms.Nodes.def.stack_layer.stack_action_quotient_postcomp_public.stackActionQuotientTotalMap
import HodgeAtoms.Nodes.def.stack_layer.equivariant_unit_functor

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans MonoidalCategory

namespace HodgeAtoms.Stack

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms

/-- Scheme labels of aligned sections commute with the map on tests. -/
theorem mixedSchemeSectionAligned {S : Scheme.{0}} (G : Grp (Over S))
    {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0,1}}
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F) (X : Over S)
    (rep : F = Pseudofunctor.ofPresheaf.{1} (yoneda.obj X))
    (x y : StackActionQuotientTotal G A) (m : x ⟶ y)
    (r : x.base.base ⟶ x.base.fiber.E) (s : y.base.base ⟶ y.base.fiber.E)
    (h : r ≫ ((torsorTotalSpace G).map m.base).hom = m.base.base ≫ s) :
    ((eqToHom (congrArg (fun K : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0,1} =>
      K.obj ⟨op x.base.base⟩) rep)).toFunctor.obj
        (coherentEquivariantMap_at G A ((torsorTotalSpace G).obj x.base)
          x.base.base r x.fiber)).down.as = m.base.base ≫
    ((eqToHom (congrArg (fun K : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{0,1} =>
      K.obj ⟨op y.base.base⟩) rep)).toFunctor.obj
        (coherentEquivariantMap_at G A ((torsorTotalSpace G).obj y.base)
          y.base.base s y.fiber)).down.as := by
  subst rep
  obtain ⟨e⟩ := coherentEquivariantMap_at_aligned G A ((torsorTotalSpace G).map m.base)
    x.fiber y.fiber m.fiber m.base.base r s h inferInstance
  have heq := Pseudofunctor.ofPresheaf.eq_of_hom e.hom
  change (coherentEquivariantMap_at G A ((torsorTotalSpace G).obj x.base)
      x.base.base r x.fiber).down.as =
    m.base.base ≫ (coherentEquivariantMap_at G A ((torsorTotalSpace G).obj y.base)
      y.base.base s y.fiber).down.as
  rw [Pseudofunctor.ofPresheaf.objEquiv_map_toFunctor_obj] at heq
  exact heq

end HodgeAtoms.Stack
