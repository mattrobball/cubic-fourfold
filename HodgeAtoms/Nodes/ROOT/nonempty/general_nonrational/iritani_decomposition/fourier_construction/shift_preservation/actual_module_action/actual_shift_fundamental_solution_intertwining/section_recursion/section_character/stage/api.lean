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
public noncomputable section
open CategoryTheory
namespace HodgeAtoms
local notation "V[" n "]" => (Units.nonZeroSubMul ℂ (Fin ((n) + 1) → ℂ) : Type)
local notation "mk[" ι "]" => TauCeti.BalancedProduct.mk (ι → ℂˣ)
variable (k : ℤ) (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]

theorem seidelTransport_fibre_char (x : BorelCohomologyRing Y ℂ) :
    seidelTransport k Y (seidelFibrePullback 0 Y x) = seidelFibrePullback k Y x := by
  letI := unitTorusAction Y
  letI : ContinuousSMul (Unit → ℂˣ) Y :=
    ⟨((continuous_apply ()).comp continuous_fst).smul continuous_snd⟩
  let χ (i : ℤ) := MonoidHom.pi (fun _ : Unit => seidelFibreCharacter i)
  have hc (i : ℤ) : Continuous (χ i) := continuous_pi fun _ => seidelFibreCharacter_continuous i
  have he : (χ 0).comp (seidelTorusShear k) = χ k := by
    apply MonoidHom.ext
    intro t
    funext i
    exact seidelFibreCharacter_zero_shear k t
  have h1 : ∀ (t : Bool → ℂˣ) (y : Y),
      seidelFibreCharacter k t • y = seidelFibreCharacter 0 (seidelTorusShear k t) • y :=
    fun t y => by rw [seidelFibreCharacter_zero_shear]
  have eq := @torusBorelPullback_comp Bool Bool Unit Y Y Y _ _ _
    _ (seidelFibreAction k Y) (seidelFibreAction_continuousSMul k Y)
    _ (seidelFibreAction 0 Y) (seidelFibreAction_continuousSMul 0 Y)
    _ _ _ (seidelTorusShear k) (seidelTorusShear_continuous k) (χ 0) (hc 0)
    (ContinuousMap.id Y) h1 (ContinuousMap.id Y) (fun _ _ => rfl) h1
  let z := (unitTorusBorelComparison_existsUnique Y).choose x
  change (seidelTransport k Y).toAlgHom (seidelFibrePullback 0 Y x) = _
  rw [seidelTransport_toAlgHom, seidelTransportHom_def]
  refine (DFunLike.congr_fun eq z).symm.trans ?_
  exact DFunLike.congr_fun (@torusBorelPullback_congr_congr Bool Unit Y Y _ _
    _ (seidelFibreAction k Y) (seidelFibreAction_continuousSMul k Y) _ _ _
    _ _ he ((hc 0).comp (seidelTorusShear_continuous k)) (hc k) (ContinuousMap.id Y)
    h1 (fun _ _ => rfl)) z

attribute [local instance high] seidelBulkVectorSMul
theorem seidelBulkStageMap (n m : ℕ) (w : C(TorusVectors Bool n × SeidelVector, V[m]))
    (hw : ∀ (s : ℂˣ) (t : Bool → ℂˣ) (u : TorusVectors Bool n) (v : SeidelVector),
      w (t • u, s • scaleSecondCoordinate (t false) v) = (t true * s ^ k) • w (u,v)) :
    letI := unitTorusAction Y
    ∃ f : torusBorelApproximation Bool (SeidelSpace k Y) n ⟶ torusBorelApproximation Unit Y m,
      ∀ (u : TorusVectors Bool n) v (y : Y), f (mk[Bool] u (seidelMk k v y)) =
        mk[Unit] (show TorusVectors Unit m from fun _ => w (u,v)) y := by
  letI := unitTorusAction Y
  let p (u : TorusVectors Bool n) (v : SeidelVector) (y : Y) :
      torusBorelApproximation Unit Y m :=
    mk[Unit] (show TorusVectors Unit m from fun _ => w (u,v)) y
  have hs (u : TorusVectors Bool n) (v : SeidelVector) (y : Y) (s : ℂˣ) :
      p u (s • v) ((s ^ k : ℂˣ) • y) = p u v y := by
    have hv : scaleSecondCoordinate 1 v = v := by
      apply Subtype.ext
      funext i
      fin_cases i
      · rfl
      · exact one_mul _
    have h := hw s 1 u v
    rw [one_smul, Pi.one_apply, Pi.one_apply, hv,one_mul] at h
    unfold p
    rw [h]
    exact Quotient.sound ⟨fun _ : Unit => s^k, rfl⟩
  let q (u : TorusVectors Bool n) : SeidelSpace k Y → torusBorelApproximation Unit Y m :=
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
          (continuous_fst.prodMk continuous_snd.fst)).prodMk continuous_snd.snd)
  have ht (t : Bool → ℂˣ) (u : TorusVectors Bool n) (x : SeidelSpace k Y) :
      q (t • u) (t • x) = q u x := by
    refine Quotient.inductionOn x ?_
    rintro ⟨v,y⟩
    change p (t • u) (scaleSecondCoordinate (t false) v) (t true • y) = p u v y
    have h := hw 1 t u v
    rw [one_smul, one_zpow, mul_one] at h
    unfold p
    rw [h]
    exact Quotient.sound ⟨fun _ : Unit => t true, rfl⟩
  let f : torusBorelApproximation Bool (SeidelSpace k Y) n ⟶ torusBorelApproximation Unit Y m :=
    TopCat.ofHom ⟨Quotient.lift (fun z => q z.1 z.2) (by
      rintro ⟨a,x⟩ ⟨b,y⟩ ⟨t,h⟩
      obtain rfl : t • b = a := congrArg Prod.fst h
      obtain rfl : t • y = x := congrArg Prod.snd h
      exact ht t b y), Continuous.quotient_lift hq _⟩
  exact ⟨f, fun _ _ _ => rfl⟩


theorem seidelBulkStageClass (m : ℕ → ℕ)
    (w : ∀ n, C(TorusVectors Bool n × SeidelVector, V[m n]))
    (hw : ∀ n (s : ℂˣ) (t : Bool → ℂˣ) (u : TorusVectors Bool n) (v : SeidelVector),
        w n (t • u, s • scaleSecondCoordinate (t false) v) = (t true * s ^ k) • w n (u,v))
    (hp : ∀ n n' (h : n ≤ n'), ∃ h' : m n ≤ m n',
      ∀ (u : TorusVectors Bool n) (v : SeidelVector),
        w n' ((fun i => padNonzero h (u i)),v) = padNonzero h' (w n (u,v))) :
    letI := unitTorusAction Y
    ∀ x : torusBorelCohomology Unit Y,
    ∃ (f : ∀ n, torusBorelApproximation Bool (SeidelSpace k Y) n ⟶
          torusBorelApproximation Unit Y (m n))
      (z : torusBorelCohomology Bool (SeidelSpace k Y)),
      (∀ n (u : TorusVectors Bool n) v (y : Y), f n (mk[Bool] u (seidelMk k v y)) =
        mk[Unit] (show TorusVectors Unit (m n) from fun _ => w n (u,v)) y) ∧
      ∀ n, z.val n = ordinaryCohomologyPullback ℂ (f n).hom (x.val (m n)) := by
  letI := unitTorusAction Y
  intro x
  choose f hf using fun n => seidelBulkStageMap k Y n (m n) (w n) (hw n)
  let z := fun n => ordinaryCohomologyPullback ℂ (f n).hom (x.val (m n))
  have hz : z ∈ torusBorelCohomology Bool (SeidelSpace k Y) := by
    apply (mem_torusBorelCohomology_iff _).mpr
    constructor
    · intro n l h
      obtain ⟨i,hi⟩ := hp n l h
      have eq : torusBorelInclusion Bool (SeidelSpace k Y) h ≫ f l =
          f n ≫ torusBorelInclusion Unit Y i := by
        apply TopCat.ext
        intro p
        induction p using TauCeti.BalancedProduct.ind with
        | h u y =>
          refine Quotient.inductionOn y ?_
          rintro ⟨v,a⟩
          erw [TopCat.comp_app, TopCat.comp_app,torusBorelInclusion_mk]
          change f l (mk[Bool] _ (seidelMk k v a)) =
            (torusBorelInclusion Unit Y i) (f n (mk[Bool] u (seidelMk k v a)))
          erw [hf l (fun i => padNonzero h (u i)) v a,hf n u v a,torusBorelInclusion_mk,hi]
      unfold z
      rw [← ordinaryCohomologyPullback_comp_stage, eq, ordinaryCohomologyPullback_comp_stage,
        torusBorelCohomology_pullback_inclusion]
    · obtain ⟨N,hN⟩ := ((mem_torusBorelCohomology_iff _).mp x.property).2
      refine ⟨N, fun n d hd => ?_⟩
      unfold z
      rw [Stack.ordinaryCohomologyPullback_apply,hN _ _ hd,map_zero]
  exact ⟨f,⟨z,hz⟩,hf,fun _ => rfl⟩

theorem seidelBulkEndpoints (l : ℤ)
    (v : SeidelVector) (i : C(Y, SeidelSpace k Y)) (hi : ∀ y, i y = seidelMk k v y)
    (he : ∀ (t : Bool → ℂˣ) (y : Y), i (seidelFibreCharacter l t • y) = t • i y)
    (m : ℕ → ℕ) (hm : ∀ n, n ≤ m n)
    (w : ∀ n, C(TorusVectors Bool n × SeidelVector, V[m n]))
    (hw : ∀ n (t : Bool → ℂˣ) (u : TorusVectors Bool n),
      w n (t • u,v) = seidelFibreCharacter l t • w n (u,v)) :
    letI := unitTorusAction Y
    ∀ (x : BorelCohomologyRing Y ℂ)
      (f : ∀ n, torusBorelApproximation Bool (SeidelSpace k Y) n ⟶
          torusBorelApproximation Unit Y (m n))
      (z : torusBorelCohomology Bool (SeidelSpace k Y)),
      (∀ n (u : TorusVectors Bool n) (y : Y), f n (mk[Bool] u (seidelMk k v y)) =
        mk[Unit] (show TorusVectors Unit (m n) from fun _ => w n (u,v)) y) →
      (∀ n, z.val n = ordinaryCohomologyPullback ℂ (f n).hom
        (((unitTorusBorelComparison_existsUnique Y).choose x).val (m n))) →
      letI := seidelFibreAction l Y
      letI := seidelFibreAction_continuousSMul l Y
      letI := seidelSpaceAction_continuousSMul k Y
      torusBorelPullback (MonoidHom.id (Bool → ℂˣ)) continuous_id i he z =
        seidelFibrePullback l Y x := by
  letI := unitTorusAction Y
  letI : ContinuousSMul (Unit → ℂˣ) Y :=
    ⟨((continuous_apply ()).comp continuous_fst).smul continuous_snd⟩
  letI := seidelFibreAction l Y
  letI := seidelFibreAction_continuousSMul l Y
  letI := seidelSpaceAction_continuousSMul k Y
  intro x f z hf hz
  let u := (unitTorusBorelComparison_existsUnique Y).choose x
  let χ := MonoidHom.pi (fun _ : Unit => seidelFibreCharacter l)
  have hc : Continuous χ := continuous_pi fun _ => seidelFibreCharacter_continuous l
  apply Subtype.ext
  funext n
  let b : C(TorusVectors Bool n, TorusVectors Unit (m n)) :=
    ⟨fun a _ => w n (a,v), continuous_pi fun _ =>
      (w n).continuous.comp (continuous_id.prodMk continuous_const)⟩
  have hb : ∀ t a, b (t • a) = χ t • b a := by
    intro t a
    funext j
    exact hw n t a
  have hy : ∀ t y, (ContinuousMap.id Y) (t • y) = χ t • (ContinuousMap.id Y) y :=
    fun _ _ => rfl
  have eq : torusBorelDescend (n := n) (MonoidHom.id (Bool → ℂˣ)) (ContinuousMap.id _)
      (fun _ _ => rfl) i he ≫ f n =
      torusBorelDescend χ b hb (ContinuousMap.id Y) hy := by
    apply TopCat.ext
    intro p
    induction p using TauCeti.BalancedProduct.ind with
    | h a y =>
      erw [TopCat.comp_app,torusBorelDescend_mk,torusBorelDescend_mk,hi]
      exact hf n a y
  change (torusBorelPullback _ _ _ he z).val n = (torusBorelPullback χ hc _ hy u).val n
  rw [torusBorelPullback_val_of_vectorMap _ _ i he n (ContinuousMap.id _) (fun _ _ => rfl),
    hz, ← ordinaryCohomologyPullback_comp_stage, eq]
  exact (torusBorelPullback_val_of_larger χ hc _ hy (hm n) b hb u).symm

theorem seidelBulkStageFormula (hk : k = -1 ∨ k = 1) (x : BorelCohomologyRing Y ℂ)
    (u : TorusVectors Bool 0) :
    letI := unitTorusAction Y
    ∃ (ψ : C(SeidelVector, V[2]))
      (_ : ∀ (s : ℂˣ) (v : SeidelVector), (ψ (s • v)).val = ((s ^ k : ℂˣ) : ℂ) • (ψ v).val)
      (f : torusBorelApproximation Bool (SeidelSpace k Y) 0 ⟶ torusBorelApproximation Unit Y 2),
      (∀ v (y : Y), f (mk[Bool] u (seidelMk k v y)) =
        mk[Unit] (show TorusVectors Unit 2 from fun _ => ψ v) y) ∧
      (seidelBulkLift k Y x).val 0 = ordinaryCohomologyPullback ℂ f.hom
        (((unitTorusBorelComparison_existsUnique Y).choose x).val 2) := by
  letI := unitTorusAction Y
  obtain ⟨m,w,h0,hm,hw,hp⟩ := seidelBulkVectorFamily k hk
  let r := (unitTorusBorelComparison_existsUnique Y).choose x
  obtain ⟨f,z,hf,hz⟩ := seidelBulkStageClass k Y m w hw hp r
  have hzero : seidelRestrictZero k Y z = seidelFibrePullback 0 Y x := by
    refine seidelBulkEndpoints k Y 0 seidelZeroVector (seidelFibreZero k Y)
      (seidelFibreZero_apply k Y) (seidelFibreZero_equivariant k Y) m hm w ?_ x f z
      (fun n a y => hf n a _ y) hz
    intro n t a
    have h := hw n 1 t a seidelZeroVector
    have he : scaleSecondCoordinate (t false) seidelZeroVector = seidelZeroVector := by
      apply Subtype.ext
      funext i
      fin_cases i <;> simp [scaleSecondCoordinate,seidelZeroVector]
    simpa [he,seidelFibreCharacter] using h
  have hinf : seidelRestrictInfinity k Y z = seidelFibrePullback k Y x := by
    refine seidelBulkEndpoints k Y k seidelInfinityVector (seidelFibreInfinity k Y)
      (seidelFibreInfinity_apply k Y) (seidelFibreInfinity_equivariant k Y) m hm w ?_ x f z
      (fun n a y => hf n a _ y) hz
    intro n t a
    have h := hw n (t false)⁻¹ t a seidelInfinityVector
    have he : (t false)⁻¹ • scaleSecondCoordinate (t false) seidelInfinityVector =
        seidelInfinityVector := by
      apply Subtype.ext
      funext i
      rw [seidelVector_smul_val]
      fin_cases i <;> simp [scaleSecondCoordinate,seidelInfinityVector]
    simpa [he,seidelFibreCharacter,inv_zpow] using h
  have eq : seidelBulkLift k Y x = z :=
    (seidelBulkLift_existsUnique k Y x).unique
      ⟨seidelBulkLift_restrictZero k Y x, seidelBulkLift_restrictInfinity k Y x⟩
      ⟨hzero,hinf.trans (seidelTransport_fibre_char k Y x).symm⟩
  rw [eq]
  suffices ∀ j, j = 2 →
      ∀ (ψ : C(SeidelVector,V[j]))
        (_ : ∀ (s : ℂˣ) (v : SeidelVector), (ψ (s • v)).val = ((s ^ k : ℂˣ) : ℂ) • (ψ v).val)
        (g : torusBorelApproximation Bool (SeidelSpace k Y) 0 ⟶ torusBorelApproximation Unit Y j),
        (∀ v (y : Y), g (mk[Bool] u (seidelMk k v y)) =
          mk[Unit] (show TorusVectors Unit j from fun _ => ψ v) y) →
        z.val 0 = ordinaryCohomologyPullback ℂ g.hom (r.val j) →
      ∃ (ψ : C(SeidelVector, V[2]))
      (_ : ∀ (s : ℂˣ) (v : SeidelVector), (ψ (s • v)).val = ((s ^ k : ℂˣ) : ℂ) • (ψ v).val)
      (f : torusBorelApproximation Bool (SeidelSpace k Y) 0 ⟶ torusBorelApproximation Unit Y 2),
      (∀ v (y : Y), f (mk[Bool] u (seidelMk k v y)) =
        mk[Unit] (show TorusVectors Unit 2 from fun _ => ψ v) y) ∧
      z.val 0 = ordinaryCohomologyPullback ℂ f.hom
        (((unitTorusBorelComparison_existsUnique Y).choose x).val 2) by
    refine this (m 0) h0 ⟨fun v => w 0 (u,v),
      (w 0).continuous.comp (continuous_const.prodMk continuous_id)⟩ ?_ (f 0) (hf 0 u) (hz 0)
    intro s v
    have h := hw 0 s 1 u v
    have he : scaleSecondCoordinate 1 v = v := by
      apply Subtype.ext
      funext i
      fin_cases i
      · rfl
      · exact one_mul _
    rw [one_smul,Pi.one_apply,Pi.one_apply,he,one_mul] at h
    exact congrArg Subtype.val h
  rintro _ rfl ψ hψ g hg eg
  exact ⟨ψ,hψ,g,hg,eg⟩

open HodgeAtoms.Stack

theorem torusBorelPullback_fibre {ι κ X Z : Type} [Finite ι] [Finite κ]
    [TopologicalSpace X] [MulAction (ι → ℂˣ) X] [ContinuousSMul (ι → ℂˣ) X]
    [TopologicalSpace Z] [MulAction (κ → ℂˣ) Z] [ContinuousSMul (κ → ℂˣ) Z]
    (φ : (ι → ℂˣ) →* (κ → ℂˣ)) (hφ : Continuous φ)
    (f : C(X, Z)) (hf : ∀ (t : ι → ℂˣ) (y : X), f (t • y) = φ t • f y)
    (z : torusBorelCohomology κ Z) {n : ℕ} (u : TorusVectors ι n) (v : TorusVectors κ n)
    (j : TopCat.of X ⟶ torusBorelApproximation ι X n)
    (l : TopCat.of X ⟶ torusBorelApproximation κ Z n)
    (hj : ∀ y : X, j y = mk[ι] u y) (hl : ∀ y : X, l y = mk[κ] v (f y)) :
    ordinaryCohomologyPullback ℂ j.hom ((torusBorelPullback φ hφ f hf z).val n) =
      ordinaryCohomologyPullback ℂ l.hom (z.val n) := by
  letI := torusRoofAction (Y := X) φ n
  let s : TopCat.of X ⟶ torusBorelRoof φ X n :=
    TopCat.ofHom ⟨fun y => mk[ι] u (v,y),
      continuous_quotient_mk'.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))⟩
  have hs : s ≫ torusBorelRoofSource φ X n = j := by
    ext y
    rw [hj]
    change TauCeti.BalancedProduct.mapRight (G := ι → ℂˣ) (E := TorusVectors ι n)
        (Prod.snd : TorusVectors κ n × X → X) (fun _ _ => rfl)
        (mk[ι] u (v,y)) = mk[ι] u y
    exact TauCeti.BalancedProduct.mapRight_mk _ _ _ _
  have ht : s ≫ torusBorelRoofTarget φ f hf n = l := by ext y; exact (hl y).symm
  have e := congrArg (ordinaryCohomologyPullback ℂ s.hom) (torusBorelPullback_spec φ hφ f hf z n)
  rw [← ordinaryCohomologyPullback_comp_stage, ← ordinaryCohomologyPullback_comp_stage, hs, ht] at e
  exact e

theorem seidelOneParameter_fibre (a b : ℤ) (X : Type) [TopologicalSpace X]
    [MulAction (Bool → ℂˣ) X] [ContinuousSMul (Bool → ℂˣ) X]
    (z : torusBorelCohomology Bool X) (u : TorusVectors Bool 2)
    (l : TopCat.of X ⟶ torusBorelApproximation Bool X 2)
    (hl : ∀ y : X, l y = mk[Bool] u y) :
    letI := loopCocharacterAction a b X
    letI := loopCocharacterAction_continuousSMul a b X
    (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ)
        (borelFibreInclusion X 2) 2).hom (torusBorelOneParameterRestriction a b X z 2) =
    (ordinaryCohomologyPullback ℂ l.hom (z.val 2)) 2 := by
  letI := loopCocharacterAction a b X
  letI := loopCocharacterAction_continuousSMul a b X
  letI := unitTorusAction X
  letI : ContinuousSMul (Unit → ℂˣ) X :=
    ⟨((continuous_apply ()).comp continuous_fst).smul continuous_snd⟩
  let v : TorusVectors Unit 2 := fun _ =>
    ⟨Pi.single 0 1, by change Pi.single 0 1 ≠ (0 : Fin (2 + 1) → ℂ); simp⟩
  let j : TopCat.of X ⟶ torusBorelApproximation Unit X 2 :=
    TopCat.ofHom ⟨fun y => mk[Unit] v y, continuous_quotient_mk'.comp (continuous_const.prodMk continuous_id)⟩
  have hj : j ≫ unitTorusBorelMap X 2 = borelFibreInclusion X 2 := by
    ext y
    exact unitTorusBorelMap_mk X 2 v y
  have e := torusBorelPullback_fibre
    ((loopCocharacter a b).comp (Pi.evalMonoidHom (fun _ : Unit => ℂˣ) ()))
    ((loopCocharacter_continuous a b).comp (continuous_apply ())) (ContinuousMap.id X)
    (fun _ _ => rfl) z v u j l (fun _ => rfl) hl
  have h := unitTorusBorelComparison_stage X 2 (torusBorelOneParameterRestriction a b X z)
  rw [torusBorelOneParameterRestriction_apply, AlgEquiv.toAlgHom_apply,
    AlgEquiv.apply_symm_apply] at h
  rw [h, ← ordinaryCohomologyPullback_comp_stage, hj] at e
  rw [← e, ordinaryCohomologyPullback_apply, borelStageRestriction_self_component,
    torusBorelOneParameterRestriction_apply]
  rfl


theorem seidelSpace_exists_mk (p : SeidelSpace k Y) :
    ∃ v y, p = seidelMk k v y := by
  refine Quotient.inductionOn p ?_
  rintro ⟨v,y⟩
  exact ⟨v,y,rfl⟩

end HodgeAtoms
