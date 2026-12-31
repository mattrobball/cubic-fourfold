module

public meta import HodgeAtoms.Blueprint.Attr

public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Kernels
public import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.pushforward_functor
import Mathlib.CategoryTheory.Equivalence
import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.local_additivity
import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.two_term_quasi_isomorphism_invariance_slice_fully_faithful
import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.two_term_quasi_isomorphism_invariance_slice_ess_surjective
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_picard_public.abelianQuotientStack_picardStructure

@[expose] public section

universe w v u

open CategoryTheory CategoryTheory.Limits Opposite MonoidalCategory

namespace HodgeAtoms.Stack

/-- Step of the quasi-isomorphism invariance: a quasi-isomorphism induces equivalences on every
slice with a braided monoidal quasi-inverse. -/
@[blueprint "def.stack_layer.users.normal_cone.two_term_quasi_isomorphism_invariance_slice_equivalence"]
theorem twoTermQuasiIsomorphism_invariance_slice_equivalence
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    {A B A' B' : Sheaf J AddCommGrpCat.{w}}
    [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
    [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
    {d : A ⟶ B} {d' : A' ⟶ B'}
    [HasKernel d] [HasKernel d'] [HasCokernel d] [HasCokernel d']
    (φ₀ : A ⟶ A') (φ₁ : B ⟶ B') (comm : d ≫ φ₁ = φ₀ ≫ d')
    (_hker : IsIso (Limits.kernel.map d d' φ₀ φ₁ comm))
    (_hcoker : IsIso (Limits.cokernel.map d d' φ₀ φ₁ comm.symm)) :
    (∀ U : C,
      let M := Classical.choose (abelianQuotientStack_picardStructure J A B d)
      let S := Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A B d))
      let M' := Classical.choose (abelianQuotientStack_picardStructure J A' B' d')
      let S' := Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A' B' d'))
      letI := M U
      letI := S U
      letI := M' U
      letI := S' U
      let F := (let restrict := J.overPullback AddCommGrpCat U; HodgeAtoms.Stack.QuotientObject.pushforward (J := J.over U) (restrict.map φ₀) (restrict.map φ₁) (restrict.map_commSq (CommSq.mk comm)).w)
      Functor.IsEquivalence F ∧
      ∃ G : sliceQuotientObjects J A' B' d' U ⥤ sliceQuotientObjects J A B d U,
        ∃ (_ : G.Braided),
          Nonempty (F ⋙ G ≅ 𝟭 _) ∧ Nonempty (G ⋙ F ≅ 𝟭 _)) := by
  intro U
  let M := Classical.choose (abelianQuotientStack_picardStructure J A B d)
  let S := Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A B d))
  let M' := Classical.choose (abelianQuotientStack_picardStructure J A' B' d')
  let S' := Classical.choose (Classical.choose_spec (abelianQuotientStack_picardStructure J A' B' d'))
  letI := M U
  letI := S U
  letI := M' U
  letI := S' U
  let F := (let restrict := J.overPullback AddCommGrpCat U; HodgeAtoms.Stack.QuotientObject.pushforward (J := J.over U) (restrict.map φ₀) (restrict.map φ₁) (restrict.map_commSq (CommSq.mk comm)).w)
  have hF : Functor.IsEquivalence F := by
    let hFF : F.FullyFaithful := Classical.choice
      (twoTermQuasiIsomorphism_invariance_slice_pushforward_fullyFaithful
        φ₀ φ₁ comm _hker _hcoker U)
    have hFaithful : F.Faithful := hFF.faithful
    have hFull : F.Full := hFF.full
    have hEssSurj : F.EssSurj :=
      twoTermQuasiIsomorphism_invariance_slice_pushforward_essSurj
        φ₀ φ₁ comm _hker _hcoker U
    exact ⟨hFaithful, hFull, hEssSurj⟩
  let e : sliceQuotientObjects J A B d U ≌ sliceQuotientObjects J A' B' d' U :=
    F.asEquivalence
  have hFB : F.Braided := by
    let restrict := J.overPullback AddCommGrpCat U
    exact Classical.choose (QuotientObject.pushforward_local_additive U
      (restrict.map φ₀) (restrict.map φ₀) (restrict.map φ₁) (restrict.map φ₁)
      (restrict.map_commSq (CommSq.mk comm)).w
      (restrict.map_commSq (CommSq.mk comm)).w).1
  let G : sliceQuotientObjects J A' B' d' U ⥤ sliceQuotientObjects J A B d U := e.inverse
  have hGB : G.Braided := by
    letI : e.functor.Braided := hFB
    letI : G.Monoidal := e.inverseMonoidal
    letI : e.IsMonoidal := inferInstance
    refine { __ := (inferInstance : G.Monoidal), braided := ?_ }
    intro X Y
    apply e.functor.map_injective
    apply (cancel_mono (e.counitIso.hom.app (Y ⊗ X))).mp
    have hL :
        e.functor.map (Functor.LaxMonoidal.μ G X Y) ≫
          e.functor.map (G.map (β_ X Y).hom) ≫ e.counitIso.hom.app (Y ⊗ X) =
        Functor.OplaxMonoidal.δ e.functor (G.obj X) (G.obj Y) ≫
          (e.counitIso.hom.app X ⊗ₘ e.counitIso.hom.app Y) ≫ (β_ X Y).hom := by
      calc
        _ = e.functor.map (Functor.LaxMonoidal.μ G X Y) ≫
            (e.counitIso.hom.app (X ⊗ Y) ≫ (β_ X Y).hom) := by
          rw [← Functor.comp_map e.inverse e.functor,
            e.counitIso.hom.naturality (β_ X Y).hom]
          simp
        _ = _ := by
          rw [← Category.assoc,
            e.functor_map_μ_inverse_comp_counitIso_hom_app_tensor]
          simp [G]
    have hR :
        Functor.OplaxMonoidal.δ e.functor (G.obj X) (G.obj Y) ≫
            (β_ (e.functor.obj (G.obj X)) (e.functor.obj (G.obj Y))).hom ≫
            Functor.LaxMonoidal.μ e.functor (G.obj Y) (G.obj X) ≫
            e.functor.map (Functor.LaxMonoidal.μ G Y X) ≫ e.counitIso.hom.app (Y ⊗ X) =
        Functor.OplaxMonoidal.δ e.functor (G.obj X) (G.obj Y) ≫
          (β_ (e.functor.obj (G.obj X)) (e.functor.obj (G.obj Y))).hom ≫
          (e.counitIso.hom.app Y ⊗ₘ e.counitIso.hom.app X) := by
      calc
        _ = Functor.OplaxMonoidal.δ e.functor (G.obj X) (G.obj Y) ≫
            (β_ (e.functor.obj (G.obj X)) (e.functor.obj (G.obj Y))).hom ≫
            Functor.LaxMonoidal.μ e.functor (G.obj Y) (G.obj X) ≫
            (e.functor.map (Functor.LaxMonoidal.μ G Y X) ≫ e.counitIso.hom.app (Y ⊗ X)) := by
          dsimp [G]
        _ = _ := by
          rw [e.functor_map_μ_inverse_comp_counitIso_hom_app_tensor]
          simpa [G, Category.assoc]
    dsimp [G] at hL hR ⊢
    simp only [Functor.map_comp, Category.assoc]
    rw [hL, Functor.map_braiding]
    calc
      _ = Functor.OplaxMonoidal.δ e.functor (G.obj X) (G.obj Y) ≫
          (β_ (e.functor.obj (G.obj X)) (e.functor.obj (G.obj Y))).hom ≫
          (e.counitIso.hom.app Y ⊗ₘ e.counitIso.hom.app X) := by
        rw [BraidedCategory.braiding_naturality]
      _ = _ := by simpa [Category.assoc] using hR.symm
  refine ⟨hF, G, hGB, ?_, ?_⟩
  · exact ⟨e.unitIso.symm⟩
  · exact ⟨e.counitIso⟩

end HodgeAtoms.Stack
