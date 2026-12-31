module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.loop_component_scalar
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.marked_lift_mono
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.line_invertible
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_mono
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback.api
public noncomputable section
open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open CategoryTheory.Pseudofunctor (CoGrothendieck)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open MarkedCurveSections


local notation "fib[" f "," T "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f T)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
local notation "h[" T "]" => schemeStack T
local notation "π(" a "," q ")" => pulledCurves a q
local notation "St[" X "]" => StackInGroupoids.toSchPseudofunctor X

local notation "Ground" => Spec (CommRingCat.of ℂ)
open scoped TensorProduct
attribute [local instance] BigJFixedMarkedChart.alg
local notation "cm(" x ")" => CoGrothendieck.map x
local notation "sm(" f ";" X "," Y ")" => (id (α := St[schemeStack X] ⟶ St[schemeStack Y]) (schemeStackMap f))

attribute [local instance] smallEtaleHasDerivedCategory
open CategoryTheory.Bicategory CategoryTheory.Pretriangulated


theorem bigJFixed_loop_marked_mono {D Q : StackInGroupoids.{0}} {n k : ℕ}
    {i : Fin n} {j : Fin k}
    {X : St[D] ⟶ markedCurveStack n} {Z : St[D] ⟶ markedCurveStack k}
    (c : MarkedFamilyContraction (X := D) i j X Z)
    (hc : ∀ {R : CommRingCat.{0}} (x : St[D].obj ⟨op (Spec R)⟩), Mono (c.map x))
    {hG : IsGroupoidValued (markedCurveStack.{0} n)}
    {hS : (markedCurveStack.{0} n).IsStack Scheme.fppfTopology}
    {hG' : IsGroupoidValued (markedCurveStack.{0} k)}
    {hS' : (markedCurveStack.{0} k).IsStack Scheme.fppfTopology}
    {L : StackFiniteLocallyFreeModule ⟨markedCurveStack n,hG,hS⟩}
    {M : StackFiniteLocallyFreeModule ⟨markedCurveStack k,hG',hS'⟩}
    (hL : IsPrestableMarkedCotangentRepresentation i hG hS L)
    (hM : IsPrestableMarkedCotangentRepresentation j hG' hS' M)
    (p : St[Q] ⟶ St[D]) (η : p ≅ p) (R : CommRingCat.{0}) (u : St[Q].obj ⟨op (Spec R)⟩)
    (r : Γ(Spec R, ⊤)) (hs : BigJFixedLoopScalar p η X L (Spec R) u r) :
    BigJFixedLoopScalar p η Z M (Spec R) u r := by
  let x := (p.app ⟨op (Spec R)⟩).toFunctor.obj u
  let w := CoGrothendieck.mk (F := St[D]) (Spec R) x
  let ω : w ⟶ w := (CoGrothendieck.ι St[D] (Spec R)).map ((η.inv.as.app ⟨op (Spec R)⟩).toNatTrans.app u)
  let A := stackFiniteLocallyFree_pullback (Z := D) X L
  let B := stackFiniteLocallyFree_pullback (Z := D) Z M
  have hA : IsMarkedCotangentRepresentationAlong i X A :=
    isMarkedCotangentRepresentationAlong_pullback i hG hS X hL
  have hB : IsMarkedCotangentRepresentationAlong j Z B :=
    isMarkedCotangentRepresentationAlong_pullback j hG' hS' Z hM
  obtain ⟨φ,hφ⟩ := bigJFixed_marked_lift_mono i j X Z c hA hB hc
  let F := ModuleCat.restrictScalars (Scheme.ΓSpecIso R).inv.hom
  let f := F.map (φ.val.app (op w))
  have hl : Module.Invertible R (F.obj (A.carrier.val.obj (op w))) :=
    bigJFixed_line_invertible i hG hS L hL R ((X.app ⟨op (Spec R)⟩).toFunctor.obj x)
  have hm : Module.Invertible R (F.obj (B.carrier.val.obj (op w))) :=
    bigJFixed_line_invertible j hG' hS' M hM R ((Z.app ⟨op (Spec R)⟩).toFunctor.obj x)
  have hi := (Module.Invertible.bijective_of_surjective (f := f.hom) (hφ R x)).1
  have hh := (BigJFixedLoopScalar_iff _ _ _ _ _ _ _).mp hs
  refine (BigJFixedLoopScalar_iff p η Z M (Spec R) u r).mpr ?_
  intro _ t
  have ht : B.carrier.val.map ω.op t = gammaSmul' B (a := w) r t := by
    apply hi
    exact (PresheafOfModules.naturality_apply φ.val ω.op t).trans
      ((hh _).trans ((gammaSmul'_pullback X L w r _).symm.trans
        (carrierMap_gammaSmul' (D := B) (D' := A) φ r t).symm))
  exact ht.trans (gammaSmul'_pullback Z M w r t)

theorem bigJFixed_loop_survivor {D Q : StackInGroupoids.{0}} {n₁ n₂ k : ℕ}
    {i₁ : Fin n₁} {i₂ : Fin n₂} {e : OneNodeMarks i₁ i₂ ≃ Fin k}
    {X : St[D] ⟶ markedCurveStack n₁} {Y : St[D] ⟶ markedCurveStack n₂} {Z : St[D] ⟶ markedCurveStack k}
    (H : OneNodeCurveCutGluing i₁ i₂ e X Y Z)
    (j : {j // j ≠ i₁})
    {hG : IsGroupoidValued (markedCurveStack.{0} n₁)}
    {hS : (markedCurveStack.{0} n₁).IsStack Scheme.fppfTopology}
    {hG' : IsGroupoidValued (markedCurveStack.{0} k)}
    {hS' : (markedCurveStack.{0} k).IsStack Scheme.fppfTopology}
    {L : StackFiniteLocallyFreeModule ⟨markedCurveStack n₁,hG,hS⟩}
    {M : StackFiniteLocallyFreeModule ⟨markedCurveStack k,hG',hS'⟩}
    (hL : IsPrestableMarkedCotangentRepresentation j.val hG hS L)
    (hM : IsPrestableMarkedCotangentRepresentation (e (.inl j)) hG' hS' M)
    (p : St[Q] ⟶ St[D]) (η : p ≅ p) (R : CommRingCat.{0}) (u : St[Q].obj ⟨op (Spec R)⟩)
    (r : Γ(Spec R, ⊤)) (hs : BigJFixedLoopScalar p η X L (Spec R) u r) :
    BigJFixedLoopScalar p η Z M (Spec R) u r := by
  let c : MarkedFamilyContraction (X := D) j.val (e (.inl j)) X Z :=
    { map := fun x => (H.glue ⟨_,x⟩).left.left.hom
      «over» := fun x => congrArg InducedCategory.Hom.hom (H.glue ⟨_,x⟩).left.w
      mark := fun x => congrArg InducedCategory.Hom.hom ((H.glue ⟨_,x⟩).left_mark j)
      natural := fun _ _ t => H.left_comm t }
  exact bigJFixed_loop_marked_mono c (fun x => (H.glue ⟨_,x⟩).mono_legs.1) hL hM p η R u r hs

theorem bigJFixed_loop_survivor_right {D Q : StackInGroupoids.{0}} {n₁ n₂ k : ℕ}
    {i₁ : Fin n₁} {i₂ : Fin n₂} {e : OneNodeMarks i₁ i₂ ≃ Fin k}
    {X : St[D] ⟶ markedCurveStack n₁} {Y : St[D] ⟶ markedCurveStack n₂} {Z : St[D] ⟶ markedCurveStack k}
    (H : OneNodeCurveCutGluing i₁ i₂ e X Y Z)
    (j : {j // j ≠ i₂})
    {hG : IsGroupoidValued (markedCurveStack.{0} n₂)}
    {hS : (markedCurveStack.{0} n₂).IsStack Scheme.fppfTopology}
    {hG' : IsGroupoidValued (markedCurveStack.{0} k)}
    {hS' : (markedCurveStack.{0} k).IsStack Scheme.fppfTopology}
    {L : StackFiniteLocallyFreeModule ⟨markedCurveStack n₂,hG,hS⟩}
    {M : StackFiniteLocallyFreeModule ⟨markedCurveStack k,hG',hS'⟩}
    (hL : IsPrestableMarkedCotangentRepresentation j.val hG hS L)
    (hM : IsPrestableMarkedCotangentRepresentation (e (.inr j)) hG' hS' M)
    (p : St[Q] ⟶ St[D]) (η : p ≅ p) (R : CommRingCat.{0}) (u : St[Q].obj ⟨op (Spec R)⟩)
    (r : Γ(Spec R, ⊤)) (hs : BigJFixedLoopScalar p η Y L (Spec R) u r) :
    BigJFixedLoopScalar p η Z M (Spec R) u r := by
  let c : MarkedFamilyContraction (X := D) j.val (e (.inr j)) Y Z :=
    { map := fun x => (H.glue ⟨_,x⟩).right.left.hom
      «over» := fun x => congrArg InducedCategory.Hom.hom (H.glue ⟨_,x⟩).right.w
      mark := fun x => congrArg InducedCategory.Hom.hom ((H.glue ⟨_,x⟩).right_mark j)
      natural := fun _ _ t => H.right_comm t }
  exact bigJFixed_loop_marked_mono c (fun x => (H.glue ⟨_,x⟩).mono_legs.2) hL hM p η R u r hs
end HodgeAtoms.Stack
