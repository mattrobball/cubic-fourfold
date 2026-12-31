module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.orbit_output
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.survivor_attach
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cut_induction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.orbit_output.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.joint_cut
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.orbit_attach

public section

set_option autoImplicit false
open CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory CategoryTheory.Sheaf MonoidalCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
set_option quotPrecheck false
local notation "R*(" f "," hS "," hX ")" =>
  unboundedTotalDirectImage (inducedEtaleRingedToposMorphism f hS hX)
local notation "SDM" T:max =>
  algebraicSpace_isDeligneMumford (Spaces.AlgSpace.ofScheme.obj T)
local notation "fst(" p "," q ")" => TauCeti.Stack.twoFiberProduct.fst.{1, 0} p q
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
local notation "value(" Y "," n "," β "," i ")" => Pseudofunctor.StrongTrans.vcomp
  (Over.Hom.left (evaluationProductMorphism Y n β))
  (schemeStackMap (WidePullback.π (fun _ : Fin n => (SmoothProjectiveComplexVariety.over Y).hom) i))

open Opposite
local notation "fib[" f "," T "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f T)
local notation "base" => Spec (CommRingCat.of ℂ)


local notation "ev(" W "," m "," β "," i "," l ")" =>
  Pseudofunctor.StrongTrans.vcomp value(W,m,β,l) (schemeStackMap (Over.Hom.left i))
attribute [local irreducible] groupSchemeActionProjectionPseudofunctor
local notation "St" => StackInGroupoids.toSchPseudofunctor
open CategoryTheory.Bicategory MarkedCurveSections

open CategoryTheory.Pseudofunctor (CoGrothendieck)
local notation "YS(" Y ")" =>
  (⟨schemeStack (SmoothProjectiveComplexVariety.scheme Y),schemeStackMap (SmoothProjectiveComplexVariety.structureMap Y)⟩ : StackOver base)
local notation "GP(" J "," Y ")" => (groupSchemeActionProduct J YS(Y)).X
local notation "pr[" J "," Y "]" => groupSchemeActionProjectionPseudofunctor J YS(Y)
local notation "I(" Q "," Y ")" => StackInGroupoids.Hom (StackOver.X Q) (schemeStack (SmoothProjectiveComplexVariety.scheme Y))
local notation "tg(" Y "," hQ "," Z "," t ")" =>
  (dmStackDerivedPullback t (SDM (SmoothProjectiveComplexVariety.scheme Y)) (And.left hQ)).obj Z

seal stableMapDMRealization in
set_option cleanup.letToHave false in
/-- The last one-node gluing extends the common loop, its surviving marked
lines and its section restrictions to the whole ordered curve. -/
theorem bigJFixed_joint_step {Q : StackOver base} (hQ : IsSeparatedDMFiniteType Q) {Y : SmoothProjectiveComplexVariety}
    (Ω : DifferentialStackModules (schemeStack Y.scheme))
    (hΩ : SheafOfModules.isFiniteLocallyFree
      (TauCeti.SheafOfModules.ringCatSheaf Ret[schemeStack Y.scheme]) Ω)
    {W₀ : StackInGroupoids.{0}} (pr₀ : St W₀ ⟶ St Q.X)
    {L₀ : Over base} [GrpObj L₀]
    {actY : DmStackGroupAction (G := L₀) (schemeStack Y.scheme) (schemeStackMap Y.structureMap)}
    (t₀ : St W₀ ⟶ St (schemeStack L₀.left))
    (w₀ : St Q.X ⟶ St W₀)
    {s₀ : St Q.X ⟶ St W₀} (us : s₀ ≫ pr₀ ≅ 𝟙 (St Q.X)) :
    let Z := complexDual ((DerivedCategory.singleFunctor (DifferentialStackModules (schemeStack Y.scheme)) 0).obj Ω)
    ∀ {J : Over base} (pt : Over.mk (𝟙 base) ⟶ J)
    (hW : IsDeligneMumford GP(J,Y))
    (act : StackInGroupoids.Hom GP(J,Y) (schemeStack Y.scheme))
    (α : (dmStackDerivedPullback act (SDM Y.scheme) hW).obj Z ⟶
      (dmStackDerivedPullback pr[J,Y] (SDM Y.scheme) hW).obj Z),
    ∀ {F : SmoothProjectiveComplexVariety} (f : F.over ⟶ Y.over),
    ∀ (n k h : ℕ) (m : Fin (n+2) → ℕ)
      {d d' : H₂(Y)} (g : StackOver.Hom Q M(Y,k,d)) (g' : StackOver.Hom Q M(Y,h,d')),
    let W := Fin.cons (n := (n+1)) (α := fun _ : Fin (n+2) => SmoothProjectiveComplexVariety) F
      (fun _ => Y)
    let f := Fin.cons (n := (n+1)) (α := fun i => (W i).over ⟶ Y.over) f (fun _ => 𝟙 Y.over)
    ∀ (β : ∀ i, H₂(W i)) (u : Fin (n+1) ↪ Fin (m 0)) (v : ∀ w : Fin (n+1), Fin (m w.succ))
      (c : Fin k → Fin (n+2)) (a : ∀ j, Fin (m (c j)))
      (x : ∀ i, StackOver.Hom Q M(W i,m i,β i)),
    let M := fun i : Fin (n+1) => m i.castSucc
    let U : Fin n ↪ Fin (M 0) := ⟨fun w => u w.castSucc,
      fun _ _ h => Fin.castSucc_injective _ (u.injective h)⟩
    let V : ∀ w : Fin n, Fin (M w.succ) := fun w => v w.castSucc
    ∀ (C : Fin h → Fin (n+1)) (A : ∀ j, Fin (M (C j)))
      (l : Fin h) (e : OneNodeMarks l (v (Fin.last n)) ≃ Fin k),
      -- the node of the prefix is the last node of the centre
      (⟨(C l).castSucc,A l⟩ : Σ i, Fin (m i)) = ⟨0,u (Fin.last n)⟩ →
      -- the other marks of the prefix and of the last piece are the marks of the whole
      (∀ t : {t // t ≠ l},
        (⟨(C t.val).castSucc,A t.val⟩ : Σ i, Fin (m i)) = ⟨c (e (.inl t)),a (e (.inl t))⟩) →
      (∀ t : {t // t ≠ v (Fin.last n)},
        (⟨Fin.last (n+1),t.val⟩ : Σ i, Fin (m i)) = ⟨c (e (.inr t)),a (e (.inr t))⟩) →
      -- the one-node gluing of the prefix with the last piece
      OneNodeCutGluing Y (β₂ := β (Fin.last (n+1))) l (v (Fin.last n)) e g'
        (x (Fin.last (n+1))) g →
      (∀ j, Nonempty Cell(Q.X,schemeStack Y.scheme;
          g'.left.vcomp ev(Y,h,d',𝟙 Y.over,j),
          (x (C j).castSucc).left.vcomp
            ev(W (C j).castSucc,m (C j).castSucc,β (C j).castSucc,f (C j).castSucc,A j))) →
    let y := fun i j => (x i).left.vcomp ev(W i,m i,β i,f i,j)
    ∀ (B : Fin (n+2) → D[Q.X]) (dB : ∀ i, B i ⟶ B i)
      (b : ∀ i j (s : I(Q,Y)), Cell(Q.X,schemeStack Y.scheme;y i j,s) → (B i ⟶ tg(Y,hQ,Z,s)))
      (E : ∀ i, Fin (m i) → StackFiniteLocallyFreeModule Q.X)
      (r : ∀ i, Fin (m i) → ∀ R : CommRingCat.{0}, (St Q.X).obj ⟨op (Spec R)⟩ → Γ(Spec R, ⊤))
      (P : PrestableTheory Y k d) (P₁ : PrestableTheory Y h d')
      (P₂ : PrestableTheory Y (m (Fin.last (n+1))) (β (Fin.last (n+1))))
      (μ : P.CurveModel) (μ₁ : P₁.CurveModel) (μ₂ : P₂.CurveModel)
      {V₀ V₁ V₂},
      bigJFixed_section_loops pr₀ w₀ us actY t₀ g P V₀ →
      bigJFixed_section_loops pr₀ w₀ us actY t₀ g' P₁ V₁ →
      bigJFixed_section_loops pr₀ w₀ us actY t₀ (x (Fin.last (n+1))) P₂ V₂ →
    ∀ ω₁ ω₂, V₁ ω₁ → V₂ ω₂ →
      (∀ j, BigJFixedSurvivor (g'.left.vcomp P₁.p) ω₁ μ₁.b j (E (C j).castSucc (A j))
        (r (C j).castSucc (A j))) →
      (∀ j, BigJFixedSurvivor ((x (Fin.last (n+1))).left.vcomp P₂.p) ω₂ μ₂.b j
        (E (Fin.last (n+1)) j) (r (Fin.last (n+1)) j)) →
      bigJFixed_orbit_output hQ Z pt hW act α M U V C A (fun i => y i.castSucc)
        (fun i => B i.castSucc) (fun i => dB i.castSucc) (fun i => b i.castSucc) g' P₁ μ₁ ω₁ →
      (∃ (A' : D[Q.X]) (d₁ : A' ⟶ A')
        (w' : ∀ j (s : I(Q,Y)), Cell(Q.X,schemeStack Y.scheme;g'.left.vcomp ev(Y,h,d',𝟙 Y.over,j),s) →
          (A' ⟶ tg(Y,hQ,Z,s))), bigJFixed_marked_orbit hQ Z pt hW act α g' P₁ μ₁ ω₁ A' d₁ w') →
      bigJFixed_marked_orbit hQ Z pt hW act α (x (Fin.last (n+1))) P₂ μ₂ ω₂
        (B (Fin.last (n+1))) (dB (Fin.last (n+1))) (b (Fin.last (n+1))) →
    ∃ ω, V₀ ω ∧ (∀ j, BigJFixedSurvivor (g.left.vcomp P.p) ω μ.b j (E (c j) (a j)) (r (c j) (a j))) ∧
      bigJFixed_orbit_output hQ Z pt hW act α m u v c a y B dB b g P μ ω := by
  intro Z J pt hW act α F f n k h m d d' g g' W f' β u v c a x M U V C A l e hl hinl hinr G cells
    y B dB b E r P P₁ P₂ μ μ₁ μ₂ V₀ V₁ V₂ H₀ H₁ H₂ ω₁ ω₂ hv₁ hv₂ s₁ s₂ out mid arm
  obtain ⟨D,a₁,a₂,q,γ,H,e₁,e₂,c₀,N,_,cart,hcell,hn⟩ :=
    bigJFixed_joint_cut μ μ₁ μ₂ g' (x (Fin.last (n+1))) g G
  obtain ⟨ω,η,hv,hc,hc₁,hc₂,bin⟩ :=
    bigJFixed_joint_binary μ μ₁ μ₂ a₁ a₂ g' (x (Fin.last (n+1))) g G q γ H e₁ e₂ c₀ hcell
      pr₀ t₀ cart w₀ us H₀ H₁ H₂ hv₁ hv₂ N hn hQ Ω hΩ
  have surv := bigJFixed_survivor_attach m u v c a C A l e hl hinl hinr H e₁ e₂ c₀
    η ω₁ ω₂ ω hc₁ hc₂ hc E r s₁ s₂
  refine ⟨ω,hv,surv.2.2,(bigJFixed_orbit_output_iff ..).mpr ?_⟩
  intro T z A₀ d₀ w orb t L R opZ node
  obtain ⟨A',d₁,w',orb'⟩ := mid
  obtain ⟨res,norm,vals⟩ := (bigJFixed_orbit_output_iff ..).mp out A' d₁ w' orb'
    (fun j => t j.castSucc) (fun j => L j.castSucc) (fun j => R j.castSucc)
    (fun j => opZ j.castSucc) (fun j => node j.castSucc)
  let z' := fun i => g'.left.vcomp ev(Y,h,d',𝟙 Y.over,i)
  refine bigJFixed_orbit_attach Y n k h m u v c a C A l e hl hinl hinr T y z z' cells
    A₀ A' B w w' b t L R d₀ d₁ dB opZ res norm vals ?_
  intro ξ
  obtain ⟨θ⟩ := bigJFixed_cell_of_values (g'.left.vcomp value(Y,h,d',l)) (z' l) (by
    intro S q
    exact (Category.comp_id _).symm)
  exact bin A₀ A' (B (Fin.last (n+1))) w w' (b (Fin.last (n+1))) (t (Fin.last n)) ξ
    (R (Fin.last n)) (θ ≪≫ ξ) pt hW act α d₀ d₁ (dB (Fin.last (n+1))) (opZ (Fin.last n))
    orb orb' arm (node (Fin.last n))

end HodgeAtoms.Stack
