module
public import HodgeAtoms.Nodes.def.locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.scheme_stack_map_representable_etale
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.mixed_glue
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.glued_tensor
import HodgeAtoms.Nodes.def.chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.etale_retraction_bridge
import HodgeAtoms.Nodes.def.locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtale_hasRank
import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_representation.api
public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
  TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Sheaf TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

attribute [local instance] CategoryTheory.uliftCategory

set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true
attribute [local irreducible] modulePullback inducedEtaleRingedToposMorphism structureSheafCommRing

local notation "Oet[" X "]" => structureSheafCommRing
  (StackInGroupoids.toSchPseudofunctor X)
local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
local notation "E[" f "," hS "," hX "]" => inducedEtaleRingedToposMorphism f hS hX
local notation "P(" m ")" => modulePullback _ _ m
local notation "DM[" T "]" => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

local notation "sm(" f ";" X "," Y ")" => (id (α := StackInGroupoids.toSchPseudofunctor (schemeStack X) ⟶
  StackInGroupoids.toSchPseudofunctor (schemeStack Y)) (schemeStackMap f))

open scoped MonoidalCategory
open CategoryTheory.Functor.Monoidal
attribute [local irreducible] modulePullbackMonoidal
open CategoryTheory.Pseudofunctor (CoGrothendieck)
open scoped TensorProduct
attribute [local irreducible] stackFiniteLocallyFree_toEtale
local notation "St[" X "]" => StackInGroupoids.toSchPseudofunctor X
local notation "Ground" => Spec (CommRingCat.of ℂ)
/-- Mixed bases computed before pullback identify the monoidal tensor of the two marked lines. -/
theorem bigJFixed_pullback_glue {Q : StackInGroupoids.{0}} (hQ : IsDeligneMumford Q)
    (J : Mod[Q])
    {n₁ n₂ : ℕ} {i₁ : Fin n₁} {i₂ : Fin n₂}
    (X : St[Q] ⟶ markedCurveStack n₁) (Y : St[Q] ⟶ markedCurveStack n₂)
    {hG : IsGroupoidValued (markedCurveStack.{0} n₁)}
    {hS : (markedCurveStack.{0} n₁).IsStack Scheme.fppfTopology}
    {hG' : IsGroupoidValued (markedCurveStack.{0} n₂)}
    {hS' : (markedCurveStack.{0} n₂).IsStack Scheme.fppfTopology}
    {L₀ : StackFiniteLocallyFreeModule ⟨markedCurveStack n₁,hG,hS⟩}
    {M₀ : StackFiniteLocallyFreeModule ⟨markedCurveStack n₂,hG',hS'⟩}
    (hL : IsPrestableMarkedCotangentRepresentation i₁ hG hS L₀)
    (hM : IsPrestableMarkedCotangentRepresentation i₂ hG' hS' M₀)
    {I : Type*} (B : I → CommRingCat.{0})
    (t : ∀ i, StackInGroupoids.Hom (schemeStack (Spec (B i))) Q)
    (ht : ∀ i, IsRepresentableWith (HoldsViaSome @Etale) (t i))
    (hcov : (etaleTopology Q.toSchPseudofunctor).CoversTop
      (fun i => ⟨AlgSpace.ofScheme.obj (Spec (B i)), t i, ht i⟩))
    (e : ∀ i, 𝟙_ Mod[schemeStack (Spec (B i))] ≅ (P(E[t i,hQ,DM[Spec (B i)]])).obj J)
    :
    let w := fun (R : CommRingCat.{0}) (t : StackInGroupoids.Hom (schemeStack (Spec R)) Q) =>
      (⟨Spec R,(t.app ⟨op (Spec R)⟩).toFunctor.obj ⟨⟨𝟙 _⟩⟩⟩ : Q.toSchPseudofunctor.CoGrothendieck)
    let L := fun R t => (ModuleCat.restrictScalars (Scheme.ΓSpecIso R).inv.hom).obj
      (L₀.carrier.val.obj (op ((CoGrothendieck.map X).obj (w R t))))
    let M := fun R t => (ModuleCat.restrictScalars (Scheme.ΓSpecIso R).inv.hom).obj
      (M₀.carrier.val.obj (op ((CoGrothendieck.map Y).obj (w R t))))
    ∀ (a b : ∀ i, L (B i) (t i)) (c d : ∀ i, M (B i) (t i))
      (E : ∀ i, B i ≃ₗ[B i] (L (B i) (t i) ⊗[B i] M (B i) (t i))),
      (∀ i, E i 1 = a i ⊗ₜ[B i] d i + b i ⊗ₜ[B i] c i) →
    let T := fun i => Spec (B i)
    (∀ i j (R : CommRingCat.{0}) (f : Spec R ⟶ T i) (g : Spec R ⟶ T j), Etale f → Etale g →
      ∀ α : Cell(schemeStack (Spec R),Q;(schemeStackMap f).vcomp (t i),(schemeStackMap g).vcomp (t j)),
      ∀ x : Spec R, ∃ (A : CommRingCat.{0}) (v : Spec A ⟶ Spec R) (y : Spec A),
        Etale v ∧ v y = x ∧
        ∃ β : Cell(schemeStack (Spec A),Q;(schemeStackMap (v ≫ f)).vcomp (t i),
          (schemeStackMap (v ≫ g)).vcomp (t j)),
        let l := fun (m : I) (a : Spec R ⟶ T m) =>
          let b : (schemeStack (T m)).toSchPseudofunctor ⟶ Q.toSchPseudofunctor := t m
          eqToIso (congrArg (fun z : (schemeStack (Spec A)).toSchPseudofunctor ⟶
            (schemeStack (T m)).toSchPseudofunctor => z ≫ b) (schemeStackMap_comp_eq v a)) ≪≫
            (α_ sm(v;Spec A,Spec R) sm(a;Spec R,T m) b)
        β ≪≫ l j g = l i f ≪≫ Bicategory.whiskerLeftIso sm(v;Spec A,Spec R) α ∧
        let F := E[schemeStackMap (v ≫ f),DM[T i],DM[Spec A]]
        let G := E[schemeStackMap (v ≫ g),DM[T j],DM[Spec A]]
        let P₁ := modulePullback.{1} _ _ F
        let P₂ := modulePullback.{1} _ _ G
        letI := modulePullbackMonoidal _ _ F
        letI := modulePullbackMonoidal _ _ G
        let c₁ := etaleModuleCompIso (t i) (schemeStackMap (v ≫ f)) hQ DM[T i] DM[Spec A]
        let c₂ := etaleModuleCompIso (t j) (schemeStackMap (v ≫ g)) hQ DM[T j] DM[Spec A]
        let m := etaleModuleTwoIso β hQ DM[Spec A]
        ∃ δ : 𝟙_ Mod[schemeStack (Spec A)] ⟶ 𝟙_ _,
          (εIso P₂).hom ≫ P₂.map (e j).hom = δ ≫ (εIso P₁).hom ≫ P₁.map (e i).hom ≫
            c₁.inv.app J ≫ m.hom.app J ≫ c₂.hom.app J ∧
          ∃ u : A,
            let W : AlgebraicSpaceEtaleObject (schemeStack (Spec A)).toSchPseudofunctor :=
              ⟨AlgSpace.ofScheme.obj (Spec A),𝟙 (schemeStack (Spec A)).toSchPseudofunctor,
                isRepresentableWith_strongTrans_id (U := Spec A) (P := @Etale) (fun _ => inferInstance)⟩
            let z := (representedGlobalSectionsEvaluation (Spec A)).symm ((Scheme.ΓSpecIso A).inv u)
            δ.val.app (op W) (1 : Oet[schemeStack (Spec A)].obj.obj (op W)) =
              chartRingSection (schemeStack (Spec A)) W z ∧
            let q := (schemeStackMap (v ≫ f)).vcomp (t i)
            let m := (CoGrothendieck.map (t i)).map (nodeChartArrow (𝟙 (Spec A) ≫ (v ≫ f)))
            let n := (CoGrothendieck.ι Q.toSchPseudofunctor (Spec A)).map
              ((β.hom.as.app ⟨op (Spec A)⟩).toNatTrans.app ⟨⟨𝟙 _⟩⟩) ≫
              (CoGrothendieck.map (t j)).map (nodeChartArrow (𝟙 (Spec A) ≫ (v ≫ g)))
            let res := fun {h : I} (p : w A q ⟶ w (B h) (t h)) (z : L (B h) (t h)) =>
              id (α := ↥(L A q)) (L₀.carrier.val.map ((CoGrothendieck.map X).map p).op z)
            let res' := fun {h : I} (p : w A q ⟶ w (B h) (t h)) (z : M (B h) (t h)) =>
              id (α := ↥(M A q)) (M₀.carrier.val.map ((CoGrothendieck.map Y).map p).op z)
            res n (a j) ⊗ₜ[A] res' n (d j) + res n (b j) ⊗ₜ[A] res' n (c j) =
              u • (res m (a i) ⊗ₜ[A] res' m (d i) + res m (b i) ⊗ₜ[A] res' m (c i))) →
    let N := fun (M : StackFiniteLocallyFreeModule Q) => (SheafOfModules.restrictScalars (structureSheafComparison Q).hom).obj
      (stackFiniteLocallyFree_toEtale M)
    Nonempty (J ≅ TauCeti.SheafOfModules.tensorProduct Oet[Q] (N (stackFiniteLocallyFree_pullback (Y := ⟨markedCurveStack n₁,hG,hS⟩) X L₀))
      (N (stackFiniteLocallyFree_pullback (Y := ⟨markedCurveStack n₂,hG',hS'⟩) Y M₀))) := by
  intro w L M a b c d E he T h N
  let M₁ := stackFiniteLocallyFree_pullback (Y := ⟨markedCurveStack n₁,hG,hS⟩) X L₀
  let M₂ := stackFiniteLocallyFree_pullback (Y := ⟨markedCurveStack n₂,hG',hS'⟩) Y M₀
  have h₁ := stackFiniteLocallyFree_toEtale_hasRank hQ M₁ 1
    (stackFiniteLocallyFree_pullback_rank (Y := ⟨markedCurveStack n₁,hG,hS⟩) X L₀ 1
      (IsPrestableMarkedCotangentRepresentation.rank_eq_one i₁ hG hS hL))
  have h₂ := stackFiniteLocallyFree_toEtale_hasRank hQ M₂ 1
    (stackFiniteLocallyFree_pullback_rank (Y := ⟨markedCurveStack n₂,hG',hS'⟩) Y M₀ 1
      (IsPrestableMarkedCotangentRepresentation.rank_eq_one i₂ hG' hS' hM))
  exact bigJFixed_mixed_glue hQ J M₁ M₂ h₁ h₂ B t ht hcov e
    a b c d E he h
end HodgeAtoms
