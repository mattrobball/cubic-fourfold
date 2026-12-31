module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.algebraic_space_etale_site
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_site

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
  TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u v w t

attribute [local instance] CategoryTheory.uliftCategory

/-- Canonical inclusion of the small étale site of `D(m)` into the total small étale site
of a diagram `D : Cᵒᵖ ⥤ AlgSpace` at indexing object `m`. On an object `(V, v)`, the structure
morphism `V ⟶ D(m)` is constructed canonically by reading off the action of `v` on objects of
the discrete fibres (the unique étale morphism representing `v`, shown étale via
`algebraicSpace_etaleSite_comparison`). -/
def simplicialSpaceEtaleSite_degreeInclusion {C : Type v} [Category.{w} C]
    (D : Cᵒᵖ ⥤ AlgSpace.{u}) (m : Cᵒᵖ) :
    AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj m)).toSchPseudofunctor ⥤
      SimplicialSpaceEtaleSite D where
  obj A :=
    let φ : A.V ⟶ D.obj m :=
      ObjectProperty.homMk
        { app := fun T => TypeCat.ofHom fun x =>
            Pseudofunctor.ofPresheaf.objEquiv T
              ((A.v.app (LocallyDiscrete.mk T)).toFunctor.obj
                ((Pseudofunctor.ofPresheaf.objEquiv T).symm x))
          naturality := fun {T₁ T₂} f => by
            ext x
            exact Pseudofunctor.ofPresheaf.eq_of_hom (X := T₂)
              ((A.v.naturality f.toLoc).hom.toNatTrans.app
                ((Pseudofunctor.ofPresheaf.objEquiv T₁).symm x)) }
    ⟨⟨A.V, m, φ⟩, by
      obtain ⟨φ₀, hφ₀, e, he⟩ := (algebraicSpace_etaleSite_comparison (D.obj m)).1 A
      have hφ : φ = φ₀ := by
        apply InducedCategory.hom_ext
        ext T x
        have h := Pseudofunctor.ofPresheaf.eq_of_hom (X := T)
          ((e.hom.iso.hom.as.app (LocallyDiscrete.mk T)).toNatTrans.app
            ((Pseudofunctor.ofPresheaf.objEquiv T).symm x))
        rw [he] at h
        exact h
      rwa [hφ]⟩
  map {A B} h :=
    ObjectProperty.homMk
      { left := EtaleSiteHom.φ h
        right := 𝟙 m
        w := by
          rw [D.map_id, Category.comp_id]
          apply InducedCategory.hom_ext
          ext T x
          exact (Pseudofunctor.ofPresheaf.eq_of_hom (X := T)
            ((h.iso.hom.as.app (LocallyDiscrete.mk T)).toNatTrans.app
              ((Pseudofunctor.ofPresheaf.objEquiv T).symm x))).symm }
  map_id _ := by
    apply InducedCategory.hom_ext
    apply CommaMorphism.ext <;> rfl
  map_comp _ _ := by
    apply InducedCategory.hom_ext
    apply CommaMorphism.ext
    · rfl
    · exact (Category.id_comp (𝟙 m)).symm




end HodgeAtoms.Stack
