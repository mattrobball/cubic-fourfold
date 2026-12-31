module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq

public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Compose a base-compatible equivalence with the test-fibre projection to package its
representing presheaf as a SpaceRep. -/
@[blueprint "coherent_fibre_representation_package"]
theorem coherentFibreRepresentationPackage
    {Rspace S : SchemePresheaf.{u}} {T : Scheme.{u}}
    {G : SchPseudofunctor.{u}}
    (c : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} Rspace).StrongTrans G)
    (t : (schemeStack T).toSchPseudofunctor.StrongTrans G)
    (hS : IsAlgebraicSpace S)
    (M : SchPseudofunctor.{u})
    (π : M ⟶ (schemeStack T).toSchPseudofunctor)
    (E₁ : Bicategory.Equivalence (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} S) M)
    (E₂ : Bicategory.Equivalence M (TauCeti.Stack.twoFiberProduct.{u + 1, u} c t))
    (baseMap : S ⟶ yoneda.obj T)
    (h₁ : E₁.hom ≫ π ≅
      CategoryTheory.Pseudofunctor.ofPresheafMap baseMap)
    (h₂ : E₂.hom ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} c t ≅ π) :
    ∃ Q : SpaceRep c t, Q.space = S ∧ HEq Q.toBase baseMap := by
  have homAppIsEquivalence {F G : SchPseudofunctor.{u}}
      (e : Bicategory.Equivalence F G) (b : Scheme.{u}ᵒᵖ) :
      (e.hom.app ⟨b⟩).toFunctor.IsEquivalence := by
    have η := Iso.mk (e.unit.hom.as.app ⟨b⟩) (e.unit.inv.as.app ⟨b⟩)
      (congrArg (fun z => z.as.app ⟨b⟩) e.unit.hom_inv_id)
      (congrArg (fun z => z.as.app ⟨b⟩) e.unit.inv_hom_id)
    have ε := Iso.mk (e.counit.hom.as.app ⟨b⟩) (e.counit.inv.as.app ⟨b⟩)
      (congrArg (fun z => z.as.app ⟨b⟩) e.counit.hom_inv_id)
      (congrArg (fun z => z.as.app ⟨b⟩) e.counit.inv_hom_id)
    apply Functor.IsEquivalence.mk' (e.inv.app ⟨b⟩).toFunctor
    · simpa using CategoryTheory.Cat.Hom.toNatIso η
    · simpa using CategoryTheory.Cat.Hom.toNatIso ε
  let E := E₁.hom ≫ E₂.hom
  have hE (b : Scheme.{u}ᵒᵖ) : (E.app ⟨b⟩).toFunctor.IsEquivalence := by
    dsimp [E]
    letI := homAppIsEquivalence E₁ b
    letI := homAppIsEquivalence E₂ b
    exact CategoryTheory.Equivalence.isEquivalence_functor
      (CategoryTheory.Equivalence.trans
        ((E₁.hom.app ⟨b⟩).toFunctor.asEquivalence)
        ((E₂.hom.app ⟨b⟩).toFunctor.asEquivalence))
  let Q : SpaceRep c t :=
    { space := S
      isAlgebraicSpace := hS
      equiv := fun b => (E.app ⟨b⟩).toFunctor
      isEquivalence := hE
      naturality := fun {b b'} u => by
        have hfun :
            (E.app ⟨b⟩ ≫ (TauCeti.Stack.twoFiberProduct.map.{u + 1, u} c t u).toCatHom).toFunctor =
              (E.app ⟨b⟩).toFunctor ⋙ TauCeti.Stack.twoFiberProduct.map.{u + 1, u} c t u := by
          rfl
        convert (CategoryTheory.Cat.Hom.toNatIso (E.naturality u.toLoc)).trans
          (eqToIso hfun) using 1 <;> rfl }
  have hProjection :
      E ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} c t ≅
        CategoryTheory.Pseudofunctor.ofPresheafMap baseMap := by
    dsimp [E]
    exact (α_ E₁.hom E₂.hom (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} c t)) ≪≫
      Bicategory.whiskerLeftIso E₁.hom h₂ ≪≫ h₁
  have hpoint (b : Scheme.{u}ᵒᵖ) (x : S.obj b) : Q.toBase.app b x = baseMap.app b x := by
    let x' : ULift (Discrete (S.obj b)) := ⟨⟨x⟩⟩
    have η := Iso.mk (hProjection.hom.as.app ⟨b⟩) (hProjection.inv.as.app ⟨b⟩)
      (congrArg (fun z => z.as.app ⟨b⟩) hProjection.hom_inv_id)
      (congrArg (fun z => z.as.app ⟨b⟩) hProjection.inv_hom_id)
    have hx := (CategoryTheory.Cat.Hom.toNatIso η).app x'
    convert (hom_eq (yoneda.obj T) hx.hom) using 1 <;> rfl
  refine ⟨Q, rfl, ?_⟩
  have h : Q.toBase = baseMap := by
    ext b x
    exact hpoint b x
  cases h
  exact HEq.rfl

end HodgeAtoms.Stack
