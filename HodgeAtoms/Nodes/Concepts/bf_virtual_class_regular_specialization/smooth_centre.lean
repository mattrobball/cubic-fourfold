module

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.zero_coordinates
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.isolate_section
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.EtaleCoordinates

public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped AlgebraicGeometry
namespace HodgeAtoms.Stack

/-- A smooth change of ambient with unchanged closed centre is locally
an etale pullback of a coordinate stabilization. Both descriptions
of the centre are Cartesian. -/
theorem regularSpecialization_smoothCentre {T X Y : Scheme.{0}}
    (i : T ⟶ Y) [IsClosedImmersion i] (j : T ⟶ X)
    (p : X ⟶ Y) [Smooth p] (h : j ≫ p = i) (z : T) :
    ∃ (V : Y.Opens) (_ : IsAffineOpen V) (_ : i z ∈ V)
      (U : Scheme.{0}) (a : U ⟶ X) (_ : IsOpenImmersion a)
      (n : ℕ) (g : U ⟶ 𝔸(ULift.{0} (Fin n); V.toScheme)) (_ : Etale g)
      (k : (i ⁻¹ᵁ V).toScheme ⟶ U),
      a ≫ p = g ≫ (𝔸(ULift.{0} (Fin n); V.toScheme) ↘ V.toScheme) ≫ V.ι ∧
      IsPullback k (i ⁻¹ᵁ V).ι a j ∧
      IsPullback k (𝟙 _) g (AffineSpace.homOfVector (i ∣_ V) (fun _ => 0)) := by
  obtain ⟨A, _, hz, n, f, hf, he⟩ := Smooth.exists_etale_affineSpace p (j z)
  obtain ⟨O, ho, heq⟩ := i.isClosedEmbedding.isInducing.isOpen_iff.mp (j ⁻¹ᵁ A).isOpen
  have hz' : i z ∈ O := show z ∈ i ⁻¹' O by rw [heq]; exact hz
  obtain ⟨_, ⟨V₀, hV, rfl⟩, hzV, hvo⟩ := Y.isBasis_affineOpens.exists_subset_of_mem_open hz' ho
  let V : Y.Opens := V₀
  let _ : IsAffine V.toScheme := (show IsAffineOpen V from hV)
  let Z := i ⁻¹ᵁ V
  let m := i ∣_ V
  have hm : m ≫ V.ι = Z.ι ≫ i := (isPullback_morphismRestrict i V).w
  have sub : Set.range (Z.ι ≫ j) ⊆ Set.range A.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨t, rfl⟩
    have ht : Z.ι t ∈ i ⁻¹' O := hvo t.property
    rw [heq] at ht
    exact ht
  let d := IsOpenImmersion.lift A.ι (Z.ι ≫ j) sub
  have hd : d ≫ A.ι = Z.ι ≫ j := IsOpenImmersion.lift_fac _ _ _
  let a := pullback.fst (A.ι ≫ p) V.ι
  let b := pullback.snd (A.ι ≫ p) V.ι
  have sq : IsPullback a b (A.ι ≫ p) V.ι := IsPullback.of_hasPullback _ _
  have hw : d ≫ A.ι ≫ p = m ≫ V.ι := by rw [← Category.assoc, hd, Category.assoc, h, hm]
  let r := sq.lift d m hw
  let C := ULift.{0} (Fin n)
  let π := 𝔸(C; V.toScheme) ↘ V.toScheme
  let π' := 𝔸(C; Y) ↘ Y
  let sq' := AffineSpace.isPullback_map (n := C) V.ι
  have hh : (a ≫ f) ≫ π' = b ≫ V.ι := by rw [Category.assoc, he, sq.w]
  let β := sq'.lift (a ≫ f) b hh
  have hβ : β ≫ π = b := sq'.lift_snd _ _ _
  have et : Etale β := by
    have s : IsPullback a (β ≫ π) (f ≫ π') V.ι := by rw [hβ, he]; exact sq
    have e : a ≫ f = β ≫ AffineSpace.map C V.ι := (sq'.lift_fst _ _ _).symm
    exact MorphismProperty.of_isPullback (s.of_bot e sq') hf
  obtain ⟨g, hg, hgπ, hrg⟩ := regularSpecialization_zeroCoordinates m r b (sq.lift_snd _ _ _) β hβ
  let o := AffineSpace.homOfVector m (fun _ : C => 0)
  have ho' : IsClosedImmersion (o ≫ π) := by rw [show o ≫ π = m from AffineSpace.homOfVector_over _ _]; infer_instance
  have : IsClosedImmersion o := IsClosedImmersion.of_comp o π
  obtain ⟨U, k, hk, hpb⟩ := regularSpecialization_isolateSection o r g hrg
  let l := U.ι ≫ a ≫ A.ι
  have hl : k ≫ l = Z.ι ≫ j := by
    unfold l
    rw [← Category.assoc, hk, ← Category.assoc, show r ≫ a = d from sq.lift_fst _ _ _, hd]
  have hp : l ≫ p = (U.ι ≫ g) ≫ π ≫ V.ι := by
    unfold l
    rw [Category.assoc, Category.assoc, sq.w, Category.assoc, ← Category.assoc g, hgπ]
  refine ⟨V, hV, hzV, _, l, inferInstance, n, U.ι ≫ g, inferInstance, k, hp, ?_, hpb⟩
  refine IsPullback.mk' hl (fun _ _ _ _ h => (cancel_mono Z.ι).mp h) ?_
  intro D f' g' e
  let q := f' ≫ (U.ι ≫ g) ≫ π
  have eq : q ≫ V.ι = g' ≫ i := by
    unfold q
    rw [Category.assoc, Category.assoc, ← hp, ← Category.assoc, e, Category.assoc, h]
  let pb := isPullback_morphismRestrict i V
  refine ⟨pb.lift q g' eq, (cancel_mono l).mp ?_, pb.lift_snd _ _ _⟩
  rw [Category.assoc, hl, ← Category.assoc, pb.lift_snd, e]

end HodgeAtoms.Stack
