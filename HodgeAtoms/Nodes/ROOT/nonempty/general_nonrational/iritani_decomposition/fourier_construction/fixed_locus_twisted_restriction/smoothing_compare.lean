module
public import HodgeAtoms.Nodes.def.locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.scheme_stack_map_representable_etale
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.pullback_glue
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
local notation "fib[" f "," V "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f V)
/-- Frames with normalized smoothing transitions glue to the product of the two marked lines. -/
theorem bigJFixed_smoothing_compare {n₁ n₂ k : ℕ} {B C D : StackInGroupoids.{0}}
    {q : StackInGroupoids.Hom C B} {s : StackInGroupoids.Hom B (schemeStack Ground)}
    (m : CurveStackModel k q s) (γ : St[D] ⟶ St[B])
    {i₁ : Fin n₁} {i₂ : Fin n₂} {e₀ : OneNodeMarks i₁ i₂ ≃ Fin k}
    {X : St[D] ⟶ markedCurveStack n₁} {Y : St[D] ⟶ markedCurveStack n₂}
    (HH : OneNodeCurveCutGluing i₁ i₂ e₀ X Y (γ ≫ m.b))
    {U M : StackOver Ground} {π₀ : StackOver.Hom U M}
    {A₀ : GWSmoothingAmbient π₀}
    {Q : StackInGroupoids.{0}} {p : St[Q] ⟶ St[D]} {r : St[Q] ⟶ St[A₀.nodes.X]}
    {h : St[A₀.total.X] ⟶ St[C]} {g : St[A₀.base.X] ⟶ St[B]}
    (y : h ≫ q ≅ A₀.family.left ≫ g)
    (b : p ≫ γ ≅ ((r ≫ (show St[A₀.nodes.X] ⟶ St[A₀.total.X] from A₀.inc.left)) ≫
      (show St[A₀.total.X] ⟶ St[A₀.base.X] from A₀.family.left)) ≫ g)
    {hG : IsGroupoidValued (markedCurveStack.{0} n₁)}
    {hS : (markedCurveStack.{0} n₁).IsStack Scheme.fppfTopology}
    {hG' : IsGroupoidValued (markedCurveStack.{0} n₂)}
    {hS' : (markedCurveStack.{0} n₂).IsStack Scheme.fppfTopology}
    {L₀ : StackFiniteLocallyFreeModule ⟨markedCurveStack n₁,hG,hS⟩}
    {M₀ : StackFiniteLocallyFreeModule ⟨markedCurveStack n₂,hG',hS'⟩}
    (hL : IsPrestableMarkedCotangentRepresentation i₁ hG hS L₀)
    (hM : IsPrestableMarkedCotangentRepresentation i₂ hG' hS' M₀)
    (hQ : IsDeligneMumford Q) (J : Mod[Q])
    {I : Type*} (B : I → CommRingCat.{0})
    (t : ∀ i, StackInGroupoids.Hom (schemeStack (Spec (B i))) Q)
    (ht : ∀ i, IsRepresentableWith (HoldsViaSome @Etale) (t i))
    (hcov : (etaleTopology Q.toSchPseudofunctor).CoversTop
      (fun i => ⟨AlgSpace.ofScheme.obj (Spec (B i)), t i, ht i⟩))
    (H : ∀ i, BigJFixedMarkedChart A₀ r (t i))
    (e : ∀ i, 𝟙_ Mod[schemeStack (Spec (B i))] ≅ (P(E[t i,hQ,DM[Spec (B i)]])).obj J)
    (C₀ : ∀ i, BigJFixedGluedChart m γ (H i) y b)
    (K : ∀ i, BigJFixedMarkedBasis (HH.glue (CoGrothendieck.mk (Spec (B i))
      (fib[(t i).vcomp p,⟨op (Spec (B i))⟩].obj ⟨⟨𝟙 _⟩⟩))) (H i) (C₀ i).F hL hM) :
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
        ∃ (D : CommRingCat.{0}) (_ : Algebra A D) (τ : D →ₐ[A] A)
          (m₁ : (H i).B →+* D) (m₂ : (H j).B →+* D) (a b c d : D),
        let _ := (H i).alg
        let _ := (H j).alg
        let h₁ := Spec.map (CommRingCat.ofHom m₁)
        let h₂ := Spec.map (CommRingCat.ofHom m₂)
        let r₀ := Spec.algebraMap A D
        Etale h₁ ∧ Etale h₂ ∧ (h₁ ≫ (H i).k) ≫ (H i).s = r₀ ≫ v ≫ f ∧
          (h₂ ≫ (H j).k) ≫ (H j).s = r₀ ≫ v ≫ g ∧
          Spec.map (CommRingCat.ofHom τ.toRingHom) ≫ h₁ = (v ≫ f) ≫ Spec.map (CommRingCat.ofHom (H i).σ.toRingHom) ∧
          Spec.map (CommRingCat.ofHom τ.toRingHom) ≫ h₂ = (v ≫ g) ≫ Spec.map (CommRingCat.ofHom (H j).σ.toRingHom) ∧
          m₂ (H j).x = a*m₁ (H i).x + b*m₁ (H i).y ∧
          m₂ (H j).y = c*m₁ (H i).x + d*m₁ (H i).y ∧ τ (a*c) = 0 ∧ τ (b*d) = 0 ∧
        let F := E[schemeStackMap (v ≫ f),DM[T i],DM[Spec A]]
        let G := E[schemeStackMap (v ≫ g),DM[T j],DM[Spec A]]
        let P₁ := modulePullback.{1} _ _ F
        let P₂ := modulePullback.{1} _ _ G
        letI := modulePullbackMonoidal _ _ F
        letI := modulePullbackMonoidal _ _ G
        let c₁ := etaleModuleCompIso (t i) (schemeStackMap (v ≫ f)) hQ DM[T i] DM[Spec A]
        let c₂ := etaleModuleCompIso (t j) (schemeStackMap (v ≫ g)) hQ DM[T j] DM[Spec A]
        let m := etaleModuleTwoIso β hQ DM[Spec A]
        (∃ δ : 𝟙_ Mod[schemeStack (Spec A)] ⟶ 𝟙_ _,
          (εIso P₂).hom ≫ P₂.map (e j).hom = δ ≫ (εIso P₁).hom ≫ P₁.map (e i).hom ≫
            c₁.inv.app J ≫ m.hom.app J ≫ c₂.hom.app J ∧
            let u := τ (a*d+b*c)
            let W : AlgebraicSpaceEtaleObject (schemeStack (Spec A)).toSchPseudofunctor :=
              ⟨AlgSpace.ofScheme.obj (Spec A),𝟙 (schemeStack (Spec A)).toSchPseudofunctor,
                isRepresentableWith_strongTrans_id (U := Spec A) (P := @Etale) (fun _ => inferInstance)⟩
            let z := (representedGlobalSectionsEvaluation (Spec A)).symm ((Scheme.ΓSpecIso A).inv u)
            δ.val.app (op W) (1 : Oet[schemeStack (Spec A)].obj.obj (op W)) =
              chartRingSection (schemeStack (Spec A)) W z) ∧
            let V : LocallyDiscrete Scheme.{0}ᵒᵖ := ⟨op (Spec D)⟩
            let x : St[schemeStack (Spec A)].obj V := ⟨⟨Spec.algebraMap A D⟩⟩
            let X₁ : St[schemeStack (H i).D].obj V := ⟨⟨Spec.map (CommRingCat.ofHom m₁) ≫ (H i).k⟩⟩
            let X₂ : St[schemeStack (H j).D].obj V := ⟨⟨Spec.map (CommRingCat.ofHom m₂) ≫ (H j).k⟩⟩
            let x₁ : St[schemeStack (Spec (B i))].obj V := ⟨⟨Spec.algebraMap A D ≫ v ≫ f⟩⟩
            let x₂ : St[schemeStack (Spec (B j))].obj V := ⟨⟨Spec.algebraMap A D ≫ v ≫ g⟩⟩
            ∃ b : fib[A₀.chart.toCurve,V].obj (fib[schemeStackMap (H i).d,V].obj X₁) ⟶
              fib[A₀.chart.toCurve,V].obj (fib[schemeStackMap (H j).d,V].obj X₂),
            ∀ (r₁ : fib[schemeStackMap (H i).s,V].obj X₁ ⟶ x₁) (r₂ : fib[schemeStackMap (H j).s,V].obj X₂ ⟶ x₂),
              cellAt (H i).χ.hom V X₁ ≫
                fib[A₀.family.left,V].map (fib[A₀.inc.left,V].map (fib[A₀.toNodes,V].map (fib[schemeStackMap (H i).a,V].map r₁))) ≫
                fib[A₀.family.left,V].map (fib[A₀.inc.left,V].map (cellAt (H i).ζ.hom V x₁) ≫
                  fib[A₀.inc.left,V].map (fib[r,V].map (cellAt β.hom V x))) =
              fib[A₀.family.left,V].map b ≫ cellAt (H j).χ.hom V X₂ ≫
                fib[A₀.family.left,V].map (fib[A₀.inc.left,V].map (fib[A₀.toNodes,V].map (fib[schemeStackMap (H j).a,V].map r₂))) ≫
                fib[A₀.family.left,V].map (fib[A₀.inc.left,V].map (cellAt (H j).ζ.hom V x₂))) →
    let N := fun (M : StackFiniteLocallyFreeModule Q) => (SheafOfModules.restrictScalars (structureSheafComparison Q).hom).obj
      (stackFiniteLocallyFree_toEtale M)
    Nonempty (J ≅ TauCeti.SheafOfModules.tensorProduct Oet[Q] (N (stackFiniteLocallyFree_pullback (Y := ⟨markedCurveStack n₁,hG,hS⟩) (p ≫ X) L₀))
      (N (stackFiniteLocallyFree_pullback (Y := ⟨markedCurveStack n₂,hG',hS'⟩) (p ≫ Y) M₀))) := by
  intro T h N
  refine bigJFixed_pullback_glue hQ J (p ≫ X) (p ≫ Y) hL hM B t ht hcov e
    (fun i => ((K i).ρ (H i).x).snd) (fun i => ((K i).ρ (H i).y).snd)
    (fun i => ((K i).τ (H i).x).snd) (fun i => ((K i).τ (H i).y).snd)
    (fun i => (K i).E) (fun i => (K i).basis) ?_
  intro i j R f g hf hg α x
  refine Exists.imp (fun A H₁ => ?_) (h i j R f g hf hg α x)
  refine Exists.imp (fun v H₂ => ?_) H₁
  refine Exists.imp (fun w H₃ => ?_) H₂
  have hv := H₃.1
  refine ⟨hv,H₃.2.1,Exists.imp (fun β H₄ => ?_) H₃.2.2⟩
  refine ⟨H₄.1,?_⟩
  refine H₄.2.elim fun O ho => ho.elim fun alg ha => ha.elim fun τ hτ =>
    hτ.elim fun m₁ hm => hm.elim fun m₂ hm' => hm'.elim fun a ha =>
    ha.elim fun b' hb => hb.elim fun c hc => hc.elim fun d hd => ?_
  have hm₁ := hd.1
  have hs := hd.2.2
  have hr := hs.2.2
  have hx := hr.2.2
  have hac := hx.2.2
  have hq := hac.2.2
  refine hq.1.elim fun δ hδ => hq.2.elim fun ε₀ hε => ?_
  exact ⟨δ,hδ.1,τ (a*d+b'*c),hδ.2,bigJFixed_glued_tensor m γ HH y b
    (C₀ i) (C₀ j) hL hM (K i) (K j) (v ≫ f) (v ≫ g) β τ m₁ m₂ a b' c d
    hs.1 hs.2.1 hr.1 hr.2.1 hx.1 hx.2.1 hac.1 hac.2.1 ε₀ hε⟩
end HodgeAtoms
