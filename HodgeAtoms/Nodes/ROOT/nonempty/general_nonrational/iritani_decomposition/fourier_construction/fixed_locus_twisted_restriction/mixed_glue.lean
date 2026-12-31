module
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.scheme_stack_map_representable_etale
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.section_glue
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.mixed_family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_chart_arrow.api
import HodgeAtoms.Nodes.def.stack_layer.scheme_stack.api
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
/-- Matching scalar changes of the mixed tensor on affine refinements identify the two lines. -/
theorem bigJFixed_mixed_glue {Q : StackInGroupoids.{0}} (hQ : IsDeligneMumford Q)
    (J : Mod[Q])
    (M K : StackFiniteLocallyFreeModule Q)
    (hM : EtaleModuleHasRank (stackFiniteLocallyFree_toEtale M) 1)
    (hK : EtaleModuleHasRank (stackFiniteLocallyFree_toEtale K) 1)
    {I : Type*} (B : I → CommRingCat.{0})
    (t : ∀ i, StackInGroupoids.Hom (schemeStack (Spec (B i))) Q)
    (ht : ∀ i, IsRepresentableWith (HoldsViaSome @Etale) (t i))
    (hcov : (etaleTopology Q.toSchPseudofunctor).CoversTop
      (fun i => ⟨AlgSpace.ofScheme.obj (Spec (B i)), t i, ht i⟩))
    (e : ∀ i, 𝟙_ Mod[schemeStack (Spec (B i))] ≅ (P(E[t i,hQ,DM[Spec (B i)]])).obj J)
    :
    let w := fun (R : CommRingCat.{0}) (t : StackInGroupoids.Hom (schemeStack (Spec R)) Q) =>
      (⟨Spec R,(t.app ⟨op (Spec R)⟩).toFunctor.obj ⟨⟨𝟙 _⟩⟩⟩ : Q.toSchPseudofunctor.CoGrothendieck)
    let L := fun (M : StackFiniteLocallyFreeModule Q) R t => (ModuleCat.restrictScalars (Scheme.ΓSpecIso R).inv.hom).obj
      (M.carrier.val.obj (op (w R t)))
    let N := fun (M : StackFiniteLocallyFreeModule Q) => (SheafOfModules.restrictScalars (structureSheafComparison Q).hom).obj
      (stackFiniteLocallyFree_toEtale M)
    let O := structureSheafCommRing Q.toSchPseudofunctor
    let Z := TauCeti.SheafOfModules.tensorProduct O (N M) (N K)
    ∀ (a b : ∀ i, L M (B i) (t i)) (c d : ∀ i, L K (B i) (t i))
      (E : ∀ i, B i ≃ₗ[B i] (L M (B i) (t i) ⊗[B i] L K (B i) (t i))),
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
            let res := fun (P : StackFiniteLocallyFreeModule Q) {h : I}
              (p : w A q ⟶ w (B h) (t h)) (z : L P (B h) (t h)) =>
              id (α := ↥(L P A q)) (P.carrier.val.map p.op z)
            res M n (a j) ⊗ₜ[A] res K n (d j) + res M n (b j) ⊗ₜ[A] res K n (c j) =
              u • (res M m (a i) ⊗ₜ[A] res K m (d i) + res M m (b i) ⊗ₜ[A] res K m (c i))) →
    Nonempty (J ≅ Z) := by
  intro w L N O Z a b c d E h T H
  have S := bigJFixed_mixed_family hQ M K hM hK B t ht a b c d E h
  refine bigJFixed_section_glue hQ J Z T t ht hcov e S.choose S.choose_spec.1 ?_
  intro i j R f g hf hg α x
  refine Exists.imp (fun A H₁ => ?_) (H i j R f g hf hg α x)
  refine Exists.imp (fun v H₂ => ?_) H₁
  refine Exists.imp (fun y H₃ => ?_) H₂
  have hv := H₃.1
  refine ⟨hv,H₃.2.1,Exists.imp (fun β H₄ => ?_) H₃.2.2⟩
  refine ⟨H₄.1,Exists.imp (fun δ H₅ => ?_) H₄.2⟩
  refine ⟨H₅.1,Exists.imp (fun u H₆ => ?_) H₅.2⟩
  have hw := compositionRepresentableEtale (schemeStackMap (v ≫ f)) (t i)
    (@schemeStackMap_representableEtale _ _ (v ≫ f) (by infer_instance)) (ht i)
  exact ⟨hw,H₆.1,S.choose_spec.2 i j A (v ≫ f) (v ≫ g) hw β u H₆.2⟩
end HodgeAtoms
