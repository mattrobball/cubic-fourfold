module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.lift_public.seidelBulkLift.api
public import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.api
import all HodgeAtoms.Nodes.«def».iritani.seidel_space.space
import all HodgeAtoms.Nodes.«def».iritani.seidel_space.fibre_cohomology
import all HodgeAtoms.Nodes.«def».iritani.seidel_space.lift
import all HodgeAtoms.Nodes.«def».iritani.seidel_space.lift_public.seidelRestrictInfinity
import all HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.parameters_public.borelToTorusPullback
import HodgeAtoms.Nodes.«def».iritani.seidel_space.transport_public.seidelTransport.api
import HodgeAtoms.Nodes.«def».iritani.seidel_space.transport_public.seidelTransportHom.api
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.pullback_comp
import HodgeAtoms.Nodes.«def».iritani.seidel_space.space.api
import HodgeAtoms.Nodes.«def».iritani.seidel_space.stage_map_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.fourier_BC_initial_columns.center_fourier_columns.center_pullback

import HodgeAtoms.Nodes.«def».iritani.seidel_space.pairing.one_parameter_pullback
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.pullback.section.api
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.pullback.api
import all HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.pullback
import all HodgeAtoms.Nodes.«def».iritani.master_equivariant_numerical_group
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.one_parameter.api
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.unit_stage
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.parameters_public.unitTorusBorelMap.api
import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback.api
import HodgeAtoms.Nodes.«def».iritani.finite_borel_complex_fibre_integration.pairing_component.api
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.one_parameter
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_numerical_group
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.section_character.api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.section_character.vector.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.section_character.vector.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.section_character.stage.api
import all HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.parameters_public.torusBorelCharacterClass
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.character_class_additive.api
import HodgeAtoms.Nodes.«def».iritani.seidel_space.fibre_cohomology_public.seidelFibreLoopParameter.api
import HodgeAtoms.Nodes.«def».iritani.seidel_space.restriction_pair
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.pairing
import HodgeAtoms.Nodes.«def».iritani.seidel_space.pairing.api
public noncomputable section
open CategoryTheory
namespace HodgeAtoms
local notation "V[" n "]" => (Units.nonZeroSubMul ℂ (Fin ((n) + 1) → ℂ) : Type)
local notation "mk[" ι "]" => TauCeti.BalancedProduct.mk (ι → ℂˣ)
variable (k : ℤ) (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]

set_option quotPrecheck false
local notation "U" => PUnit.{1}
attribute [local instance high] seidelBulkVectorSMul
theorem seidelFibreStageMap (n m : ℕ) (w : C(TorusVectors Bool n × SeidelVector, V[m]))
    (hw : ∀ (s : ℂˣ) (t : Bool → ℂˣ) (u : TorusVectors Bool n) (v : SeidelVector),
      w (t • u, s • scaleSecondCoordinate (t false) v) = (s * t false) • w (u,v)) :
    letI : MulAction ℂˣ U := PUnit.mulAction
    letI : ContinuousSMul ℂˣ U := ⟨continuous_const⟩
    letI := unitTorusAction U
    ∃ f : torusBorelApproximation Bool (SeidelSpace k Y) n ⟶ torusBorelApproximation Unit U m,
      ∀ (u : TorusVectors Bool n) v (y : Y), f (mk[Bool] u (seidelMk k v y)) =
        mk[Unit] (show TorusVectors Unit m from fun _ => w (u,v)) PUnit.unit := by
  letI : MulAction ℂˣ U := PUnit.mulAction
  letI : ContinuousSMul ℂˣ U := ⟨continuous_const⟩
  letI := unitTorusAction U
  let p (u : TorusVectors Bool n) (v : SeidelVector) (y : Y) :
      torusBorelApproximation Unit U m :=
    mk[Unit] (show TorusVectors Unit m from fun _ => w (u,v)) PUnit.unit
  have hs (u : TorusVectors Bool n) (v : SeidelVector) (y : Y) (s : ℂˣ) :
      p u (s • v) ((s ^ k : ℂˣ) • y) = p u v y := by
    have hv : scaleSecondCoordinate 1 v = v := by
      apply Subtype.ext
      funext i
      fin_cases i
      · rfl
      · exact one_mul _
    have h := hw s 1 u v
    rw [one_smul, Pi.one_apply, hv,mul_one] at h
    unfold p
    rw [h]
    exact Quotient.sound ⟨fun _ : Unit => s, rfl⟩
  let q (u : TorusVectors Bool n) : SeidelSpace k Y → torusBorelApproximation Unit U m :=
    Quotient.lift (fun z : SeidelVector × Y => p u z.1 z.2) (by
      rintro ⟨a,x⟩ ⟨b,y⟩ ⟨s,h⟩
      obtain rfl : s • b = a := congrArg Prod.fst h
      obtain rfl : (s^k : ℂˣ) • y = x := congrArg Prod.snd h
      exact hs u b y s)
  have hq : Continuous (fun z : TorusVectors Bool n × SeidelSpace k Y => q z.1 z.2) := by
    haveI : LocallyCompactSpace V[n] :=
      (isOpen_ne_fun (continuous_id : Continuous (fun x : Fin (n+1) → ℂ => x))
        (continuous_const (y := 0))).isOpenEmbedding_subtypeVal.locallyCompactSpace
    haveI : LocallyCompactSpace (TorusVectors Bool n) :=
      inferInstanceAs (LocallyCompactSpace (Bool → V[n]))
    apply Topology.IsQuotientMap.continuous_lift_prod_right
      (f := fun p : SeidelVector × Y => seidelMk k p.1 p.2)
    · exact isQuotientMap_quotient_mk'
    · exact continuous_quotient_mk'.comp
        ((continuous_pi fun _ : Unit => w.continuous.comp
          (continuous_fst.prodMk continuous_snd.fst)).prodMk continuous_const)
  have ht (t : Bool → ℂˣ) (u : TorusVectors Bool n) (x : SeidelSpace k Y) :
      q (t • u) (t • x) = q u x := by
    refine Quotient.inductionOn x ?_
    rintro ⟨v,y⟩
    change p (t • u) (scaleSecondCoordinate (t false) v) (t true • y) = p u v y
    have h := hw 1 t u v
    rw [one_smul, one_mul] at h
    unfold p
    rw [h]
    exact Quotient.sound ⟨fun _ : Unit => t false, rfl⟩
  let f : torusBorelApproximation Bool (SeidelSpace k Y) n ⟶ torusBorelApproximation Unit U m :=
    TopCat.ofHom ⟨Quotient.lift (fun z => q z.1 z.2) (by
      rintro ⟨a,x⟩ ⟨b,y⟩ ⟨t,h⟩
      obtain rfl : t • b = a := congrArg Prod.fst h
      obtain rfl : t • y = x := congrArg Prod.snd h
      exact ht t b y), Continuous.quotient_lift hq _⟩
  exact ⟨f, fun _ _ _ => rfl⟩


theorem seidelFibreStageClass (m : ℕ → ℕ)
    (w : ∀ n, C(TorusVectors Bool n × SeidelVector, V[m n]))
    (hw : ∀ n (s : ℂˣ) (t : Bool → ℂˣ) (u : TorusVectors Bool n) (v : SeidelVector),
        w n (t • u, s • scaleSecondCoordinate (t false) v) = (s * t false) • w n (u,v))
    (hp : ∀ n n' (h : n ≤ n'), ∃ h' : m n ≤ m n',
      ∀ (u : TorusVectors Bool n) (v : SeidelVector),
        w n' ((fun i => padNonzero h (u i)),v) = padNonzero h' (w n (u,v))) :
    letI : MulAction ℂˣ U := PUnit.mulAction
    letI : ContinuousSMul ℂˣ U := ⟨continuous_const⟩
    letI := unitTorusAction U
    ∀ x : torusBorelCohomology Unit U,
    ∃ (f : ∀ n, torusBorelApproximation Bool (SeidelSpace k Y) n ⟶
          torusBorelApproximation Unit U (m n))
      (z : torusBorelCohomology Bool (SeidelSpace k Y)),
      (∀ n (u : TorusVectors Bool n) v (y : Y), f n (mk[Bool] u (seidelMk k v y)) =
        mk[Unit] (show TorusVectors Unit (m n) from fun _ => w n (u,v)) PUnit.unit) ∧
      ∀ n, z.val n = ordinaryCohomologyPullback ℂ (f n).hom (x.val (m n)) := by
  letI : MulAction ℂˣ U := PUnit.mulAction
  letI : ContinuousSMul ℂˣ U := ⟨continuous_const⟩
  letI := unitTorusAction U
  intro x
  choose f hf using fun n => seidelFibreStageMap k Y n (m n) (w n) (hw n)
  let z := fun n => ordinaryCohomologyPullback ℂ (f n).hom (x.val (m n))
  have hz : z ∈ torusBorelCohomology Bool (SeidelSpace k Y) := by
    apply (mem_torusBorelCohomology_iff _).mpr
    constructor
    · intro n l h
      obtain ⟨i,hi⟩ := hp n l h
      have eq : torusBorelInclusion Bool (SeidelSpace k Y) h ≫ f l =
          f n ≫ torusBorelInclusion Unit U i := by
        apply TopCat.ext
        intro p
        induction p using TauCeti.BalancedProduct.ind with
        | h u y =>
          refine Quotient.inductionOn y ?_
          rintro ⟨v,a⟩
          erw [TopCat.comp_app, TopCat.comp_app,torusBorelInclusion_mk]
          change f l (mk[Bool] _ (seidelMk k v a)) =
            (torusBorelInclusion Unit U i) (f n (mk[Bool] u (seidelMk k v a)))
          erw [hf l (fun i => padNonzero h (u i)) v a,hf n u v a,torusBorelInclusion_mk,hi]
      unfold z
      rw [← ordinaryCohomologyPullback_comp_stage, eq, ordinaryCohomologyPullback_comp_stage,
        torusBorelCohomology_pullback_inclusion]
    · obtain ⟨N,hN⟩ := ((mem_torusBorelCohomology_iff _).mp x.property).2
      refine ⟨N, fun n d hd => ?_⟩
      unfold z
      rw [Stack.ordinaryCohomologyPullback_apply,hN _ _ hd,map_zero]
  exact ⟨f,⟨z,hz⟩,hf,fun _ => rfl⟩

theorem seidelFibreStageEndpoints (l : ℤ) (ρ : (Bool → ℂˣ) →* ℂˣ) (hρ : Continuous ρ)
    (v : SeidelVector) (i : C(Y, SeidelSpace k Y)) (hi : ∀ y, i y = seidelMk k v y)
    (he : ∀ (t : Bool → ℂˣ) (y : Y), i (seidelFibreCharacter l t • y) = t • i y)
    (m : ℕ → ℕ) (hm : ∀ n, n ≤ m n)
    (w : ∀ n, C(TorusVectors Bool n × SeidelVector, V[m n]))
    (hw : ∀ n (t : Bool → ℂˣ) (u : TorusVectors Bool n),
      w n (t • u,v) = ρ t • w n (u,v)) :
    letI : MulAction ℂˣ U := PUnit.mulAction
    letI : ContinuousSMul ℂˣ U := ⟨continuous_const⟩
    letI := unitTorusAction U
    ∀ (f : ∀ n, torusBorelApproximation Bool (SeidelSpace k Y) n ⟶
          torusBorelApproximation Unit U (m n))
      (z : torusBorelCohomology Bool (SeidelSpace k Y)),
      (∀ n (u : TorusVectors Bool n) (y : Y), f n (mk[Bool] u (seidelMk k v y)) =
        mk[Unit] (show TorusVectors Unit (m n) from fun _ => w n (u,v)) PUnit.unit) →
      (∀ n, z.val n = ordinaryCohomologyPullback ℂ (f n).hom
        (((unitTorusBorelComparison_existsUnique U).choose (borelLambda U ℂ)).val (m n))) →
      letI := seidelFibreAction l Y
      letI := seidelFibreAction_continuousSMul l Y
      letI := seidelSpaceAction_continuousSMul k Y
      torusBorelPullback (MonoidHom.id (Bool → ℂˣ)) continuous_id i he z =
        torusBorelCharacterClass Bool Y ρ hρ := by
  letI : MulAction ℂˣ U := PUnit.mulAction
  letI : ContinuousSMul ℂˣ U := ⟨continuous_const⟩
  letI := unitTorusAction U
  letI : ContinuousSMul (Unit → ℂˣ) U :=
    ⟨((continuous_apply ()).comp continuous_fst).smul continuous_snd⟩
  letI := seidelFibreAction l Y
  letI := seidelFibreAction_continuousSMul l Y
  letI := seidelSpaceAction_continuousSMul k Y
  intro f z hf hz
  let u := (unitTorusBorelComparison_existsUnique U).choose (borelLambda U ℂ)
  let χ := MonoidHom.pi (fun _ : Unit => ρ)
  have hc : Continuous χ := continuous_pi fun _ => hρ
  apply Subtype.ext
  funext n
  let b : C(TorusVectors Bool n, TorusVectors Unit (m n)) :=
    ⟨fun a _ => w n (a,v), continuous_pi fun _ =>
      (w n).continuous.comp (continuous_id.prodMk continuous_const)⟩
  have hb : ∀ t a, b (t • a) = χ t • b a := by
    intro t a
    funext j
    exact hw n t a
  have hy : ∀ t y, (ContinuousMap.const Y PUnit.unit) (t • y) = χ t • (ContinuousMap.const Y PUnit.unit) y :=
    fun _ _ => rfl
  have eq : torusBorelDescend (n := n) (MonoidHom.id (Bool → ℂˣ)) (ContinuousMap.id _)
      (fun _ _ => rfl) i he ≫ f n =
      torusBorelDescend χ b hb (ContinuousMap.const Y PUnit.unit) hy := by
    apply TopCat.ext
    intro p
    induction p using TauCeti.BalancedProduct.ind with
    | h a y =>
      erw [TopCat.comp_app,torusBorelDescend_mk,torusBorelDescend_mk,hi]
      exact hf n a y
  change (torusBorelPullback _ _ _ he z).val n = (torusBorelPullback χ hc (ContinuousMap.const Y PUnit.unit) hy u).val n
  rw [torusBorelPullback_val_of_vectorMap _ _ i he n (ContinuousMap.id _) (fun _ _ => rfl),
    hz, ← ordinaryCohomologyPullback_comp_stage, eq]
  exact (torusBorelPullback_val_of_larger χ hc _ hy (hm n) b hb u).symm


theorem seidelGysinZero_stage (u : TorusVectors Bool 0) :
    letI : MulAction ℂˣ U := PUnit.mulAction
    letI : ContinuousSMul ℂˣ U := ⟨continuous_const⟩
    letI := unitTorusAction U
    ∃ (ψ : C(SeidelVector, V[1]))
      (_ : ∀ (s : ℂˣ) (v : SeidelVector), ψ (s • v) = s • ψ v)
      (f : torusBorelApproximation Bool (SeidelSpace k Y) 0 ⟶ torusBorelApproximation Unit U 1),
      (∀ v (y : Y), f (mk[Bool] u (seidelMk k v y)) =
        mk[Unit] (show TorusVectors Unit 1 from fun _ => ψ v) PUnit.unit) ∧
      (seidelGysinZero k Y 1).val 0 = ordinaryCohomologyPullback ℂ f.hom
        (((unitTorusBorelComparison_existsUnique U).choose (borelLambda U ℂ)).val 1) := by
  letI : MulAction ℂˣ U := PUnit.mulAction
  letI : ContinuousSMul ℂˣ U := ⟨continuous_const⟩
  letI := unitTorusAction U
  obtain ⟨a,ha,hp⟩ := seidelBulkPair
  let w (n : ℕ) : C(TorusVectors Bool n × SeidelVector, V[n+1]) :=
    ⟨fun z => a n (z.1 false,z.2),
      (a n).continuous.comp (((continuous_apply false).comp continuous_fst).prodMk continuous_snd)⟩
  have hw : ∀ n (s : ℂˣ) (t : Bool → ℂˣ) (x : TorusVectors Bool n) (v : SeidelVector),
      w n (t • x,s • scaleSecondCoordinate (t false) v) = (s * t false) • w n (x,v) :=
    fun n s t x v => ha n s (t false) (x false) v
  let r := (unitTorusBorelComparison_existsUnique U).choose (borelLambda U ℂ)
  obtain ⟨f,z,hf,hz⟩ := seidelFibreStageClass k Y (fun n => n+1) w hw
    (fun n m h => ⟨Nat.succ_le_succ h, fun x v => hp n m h (x false) v⟩) r
  have hzero : seidelRestrictZero k Y z = seidelFibreLoopParameter 0 Y := by
    rw [seidelFibreLoopParameter_def]
    refine seidelFibreStageEndpoints k Y 0 _ (continuous_apply false) seidelZeroVector (seidelFibreZero k Y)
      (seidelFibreZero_apply k Y) (seidelFibreZero_equivariant k Y) (fun n => n+1) Nat.le_succ w ?_ f z
      (fun n x y => hf n x _ y) hz
    intro n t x
    have h := hw n 1 t x seidelZeroVector
    have he : scaleSecondCoordinate (t false) seidelZeroVector = seidelZeroVector := by
      apply Subtype.ext
      funext i
      fin_cases i <;> simp [scaleSecondCoordinate,seidelZeroVector]
    rw [one_smul,he,one_mul] at h
    exact h
  have hinf : seidelRestrictInfinity k Y z = 0 := by
    letI := seidelFibreAction k Y
    letI := seidelFibreAction_continuousSMul k Y
    have hc : Continuous (1 : (Bool → ℂˣ) →* ℂˣ) := continuous_const
    refine Eq.trans ?_ (torusBorelCharacterClass_one (Y := Y) hc)
    refine seidelFibreStageEndpoints k Y k 1 hc seidelInfinityVector (seidelFibreInfinity k Y)
      (seidelFibreInfinity_apply k Y) (seidelFibreInfinity_equivariant k Y) (fun n => n+1) Nat.le_succ w ?_ f z
      (fun n x y => hf n x _ y) hz
    intro n t x
    have h := hw n (t false)⁻¹ t x seidelInfinityVector
    have he : (t false)⁻¹ • scaleSecondCoordinate (t false) seidelInfinityVector =
        seidelInfinityVector := by
      apply Subtype.ext
      funext i
      rw [seidelVector_smul_val]
      fin_cases i <;> simp [scaleSecondCoordinate,seidelInfinityVector]
    rw [he,inv_mul_cancel] at h
    exact h
  have eq : seidelGysinZero k Y 1 = z := by
    let e : SeidelFibreCohomology 0 Y := (-1 : ℂ) • (1 : SeidelFibreCohomology 0 Y)
    have hc : seidelFibreLoopParameter 0 Y + seidelFibreLoopParameter 0 Y * e = 0 := by
      unfold e
      rw [mul_smul_comm, mul_one]
      exact (congrArg (fun t : SeidelFibreCohomology 0 Y =>
        t + (-1 : ℂ) • seidelFibreLoopParameter 0 Y) (one_smul ℂ (seidelFibreLoopParameter 0 Y)).symm).trans
          (by rw [← add_smul, add_neg_cancel, zero_smul])
    apply (seidelRestrictionPair_existsUnique k Y (seidelFibreLoopParameter 0 Y) e).unique
    · rw [seidelGysinZero_restrictZero, seidelGysinZero_restrictInfinity, hc, map_zero, mul_one]
      exact ⟨rfl,rfl⟩
    · rw [hzero,hinf,hc,map_zero]
      exact ⟨rfl,rfl⟩
  rw [eq]
  refine ⟨⟨fun v => w 0 (u,v), (w 0).continuous.comp (continuous_const.prodMk continuous_id)⟩,
    ?_, f 0, hf 0 u, hz 0⟩
  intro s v
  have h := hw 0 s 1 u v
  have he : scaleSecondCoordinate 1 v = v := by
    apply Subtype.ext
    funext i
    fin_cases i
    · rfl
    · exact one_mul _
  rw [one_smul,Pi.one_apply,he,mul_one] at h
  exact h

end HodgeAtoms
