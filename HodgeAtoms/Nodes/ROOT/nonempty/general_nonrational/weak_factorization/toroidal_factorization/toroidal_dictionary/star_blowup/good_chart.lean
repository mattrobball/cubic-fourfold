module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.toroidal_boundary_complex.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realizes_subdivision
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realization_exists.chart_coordinates
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realization_exists.good_neighbourhood
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realization_unique_local_package.chart_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realization_unique_local_package.source_chart_fields
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.Topology.JacobsonSpace

/-!
# Charts of a realization which meet only faces of one cell
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
  CartesianMonoidalCategory

local notation "𝐒" => Spec (CommRingCat.of ℂ)

namespace HodgeAtoms

/-- A point of a stratum of the boundary complex specializes to a closed point of the stratum. -/
theorem exists_closed_point_carrier {X S : Scheme.{0}} [JacobsonSpace S] (s : X ⟶ S)
    [LocallyOfFiniteType s] {U : Set X} [Finite (toroidalBoundaryComplex X U).Ray]
    {c : (toroidalBoundaryComplex X U).Cell} {z : X} (hz : z ∈ toroidalBoundaryComplex.carrier c) :
    ∃ p ∈ toroidalBoundaryComplex.carrier c, IsClosed ({p} : Set X) ∧ p ∈ closure ({z} : Set X) := by
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace s
  let F : Set X := ⋃ r ∈ {r | r ∉ (toroidalBoundaryComplex X U).rays c},
    (toroidalBoundaryComplex.component r : Set X)
  have hF : IsClosed F := Set.Finite.isClosed_biUnion (Set.toFinite _) fun r _ =>
    (toroidalBoundaryComplex.component r).isClosed
  have hzF : z ∉ F := by
    intro h
    obtain ⟨r, hr, hzr⟩ := Set.mem_iUnion₂.1 h
    exact hr ((toroidalBoundaryComplex.mem_rays_iff_of_mem_carrier c hz r).2 hzr)
  obtain ⟨p, ⟨hp, hpF⟩, hpc⟩ := nonempty_inter_closedPoints (X := X) (Z := closure {z} ∩ Fᶜ)
    ⟨z, subset_closure rfl, hzF⟩ (isClosed_closure.isLocallyClosed.inter
      hF.isOpen_compl.isLocallyClosed)
  refine ⟨p, ?_, hpc, hp⟩
  rw [toroidalBoundaryComplex.carrier_eq_closure_inter_level c]
  refine ⟨closure_mono (Set.singleton_subset_iff.2 hz) hp, fun r => ⟨fun hpr => ?_, fun hr => ?_⟩⟩
  · by_contra hr
    exact hpF (Set.mem_iUnion₂.2 ⟨r, hr, hpr⟩)
  · exact closure_minimal (Set.singleton_subset_iff.2
      ((toroidalBoundaryComplex.mem_rays_iff_of_mem_carrier c hz r).1 hr))
      (toroidalBoundaryComplex.component r).isClosed hp

/-- Let `f` realize the subdivision `Δ` over `W`. Every closed point `p` of `W`, in a cell `c`, has a
toroidal chart with target the product of the affine space on the rays of `c` and a split torus,
which meets only faces of `c`, identifies the coordinate hyperplanes with the boundary components,
and over which `f` is the pullback of the toric morphism of `Δ` at `c`. -/
theorem RealizesSubdivision.exists_good_chart {W V : Over 𝐒}
    [IsIntegral W.left] [IsSeparated W.hom] [LocallyOfFiniteType W.hom] [QuasiCompact W.hom]
    [IsIntegral V.left] [IsSeparated V.hom] [LocallyOfFiniteType V.hom] [QuasiCompact V.hom]
    {U : W.left.Opens} {hK : (toroidalBoundaryComplex W.left (U : Set W.left)).IsRegular}
    {Δ : (ConeComplex.mk _ hK).Subdivision} {f : V ⟶ W} (hf : RealizesSubdivision W V U hK Δ f)
    [∀ c, Fintype ((ConeComplex.mk _ hK).rays c)] (p : W.left) (hp : IsClosed ({p} : Set W.left)) :
    ∃ (c : (ConeComplex.mk _ hK).Cell) (η : ToroidalChartAtPoint W U p) (m : ℕ)
      (e : η.chart.X.X ≅ 𝔸((ConeComplex.mk _ hK).rays c; 𝐒).asOver 𝐒 ⊗
        (splitTorusOver 𝐒 (Fin m)).X),
      p ∈ toroidalBoundaryComplex.carrier c ∧
      topologicalKrullDim W.left = (Nat.card ((ConeComplex.mk _ hK).rays c) + m : ℕ) ∧
      (∀ z ∈ η.chart.V, ∀ d : (ConeComplex.mk _ hK).Cell,
        z ∈ toroidalBoundaryComplex.carrier d → (ConeComplex.mk _ hK).faceLE d c) ∧
      (∀ y : η.chart.X.X.left, y ∈ Set.range η.chart.X.embedding.left ↔
        ∀ r, (e.hom ≫ fst _ _).left y ∉
          (𝔸((ConeComplex.mk _ hK).rays c; 𝐒)).zeroLocus (U := ⊤) {AffineSpace.coord 𝐒 r}) ∧
      (∀ (r : (ConeComplex.mk _ hK).rays c) (x : η.chart.V.toScheme),
        (e.hom ≫ fst _ _).left (η.chart.eta x) ∈
          (𝔸((ConeComplex.mk _ hK).rays c; 𝐒)).zeroLocus (U := ⊤) {AffineSpace.coord 𝐒 r} ↔
        η.chart.V.ι x ∈ toroidalBoundaryComplex.component r.1) ∧
      ∃ q, IsPullback (f.left ∣_ η.chart.V) q ((η.chart.eta ≫ e.hom.left) ≫
        (fst (𝔸((ConeComplex.mk _ hK).rays c; 𝐒).asOver 𝐒) (splitTorusOver 𝐒 (Fin m)).X).left)
        (Δ.toricMap c).left := by
  have := hK.finite_ray
  obtain rfl : ‹∀ c, Fintype ((ConeComplex.mk _ hK).rays c)› = fun c => Fintype.ofFinite _ :=
    Subsingleton.elim _ _
  let _ : ∀ c : (ConeComplex.mk _ hK).Cell, Fintype ((ConeComplex.mk _ hK).rays c) :=
    fun c => Fintype.ofFinite _
  obtain ⟨c, hc⟩ := toroidalBoundaryComplex.exists_mem_carrier (U := (U : Set W.left)) p
  obtain ⟨η, m, hdim, e, h1, h2, ⟨ψ⟩⟩ := hf.exists_chart p hp c hc
  obtain ⟨hbs, hb⟩ := smooth_chart_coordinates η e
  obtain ⟨O, hpO, hO⟩ := @exists_open_forall_faceLE W _ _ U hK p c hc _ η.chart.p_mem_V
    ((η.chart.eta ≫ e.hom.left) ≫
      (fst (𝔸((ConeComplex.mk _ hK).rays c; 𝐒).asOver 𝐒) (splitTorusOver 𝐒 (Fin m)).X).left) hbs h2
  have hle : η.chart.V ⊓ O ≤ η.chart.V := inf_le_left
  have hι (x : (η.chart.V ⊓ O).toScheme) :
      η.chart.V.ι (W.left.homOfLE hle x) = (η.chart.V ⊓ O).ι x := by
    rw [← Scheme.Hom.comp_apply, Scheme.homOfLE_ι]
  have hetale : Etale (W.left.homOfLE hle ≫ η.chart.eta) := by
    have := η.chart.eta_etale
    infer_instance
  let η' : ToroidalChartAtPoint W U p :=
    ⟨⟨η.chart.V ⊓ O, ⟨η.chart.p_mem_V, hpO⟩, η.chart.X, W.left.homOfLE hle ≫ η.chart.eta,
      by rw [Category.assoc, η.chart.eta_over_base, Scheme.homOfLE_ι_assoc], hetale⟩, fun x => by
        rw [← hι x, η.torus_preimage, Scheme.Hom.comp_apply]⟩
  have h3 := (isPullback_of_overMk_iso (f.left ∣_ η.chart.V) (η.chart.eta ≫ e.hom.left)
    (Δ.toricMap c ▷ (splitTorusOver 𝐒 (Fin m)).X).left ψ).paste_vert
      ((isPullback_whiskerRight_fst (Δ.toricMap c) (splitTorusOver 𝐒 (Fin m)).X).map
        (Over.forget 𝐒))
  obtain ⟨q₄, h4⟩ : ∃ q₄, IsPullback (f.left ∣_ (η.chart.V ⊓ O)) q₄ (W.left.homOfLE hle ≫
      (η.chart.eta ≫ e.hom.left) ≫
        (fst (𝔸((ConeComplex.mk _ hK).rays c; 𝐒).asOver 𝐒) (splitTorusOver 𝐒 (Fin m)).X).left)
      (Δ.toricMap c).left := ⟨_, isPullback_morphismRestrict_homOfLE hle h3⟩
  refine ⟨c, η', m, e, hc, hdim, fun z hz => hO z hz.2, h1, fun r x => ?_, q₄, ?_⟩
  · have h5 := h2 r (W.left.homOfLE hle x)
    rw [hι x] at h5
    change (e.hom ≫ fst _ _).left ((W.left.homOfLE hle ≫ η.chart.eta) x) ∈ _ ↔ _
    rw [Scheme.Hom.comp_apply]
    exact h5
  · have h6 : ((W.left.homOfLE hle ≫ η.chart.eta) ≫ e.hom.left) ≫
        (fst (𝔸((ConeComplex.mk _ hK).rays c; 𝐒).asOver 𝐒) (splitTorusOver 𝐒 (Fin m)).X).left =
        W.left.homOfLE hle ≫ (η.chart.eta ≫ e.hom.left) ≫
        (fst (𝔸((ConeComplex.mk _ hK).rays c; 𝐒).asOver 𝐒) (splitTorusOver 𝐒 (Fin m)).X).left :=
      (congrArg (· ≫ (fst (𝔸((ConeComplex.mk _ hK).rays c; 𝐒).asOver 𝐒)
        (splitTorusOver 𝐒 (Fin m)).X).left) (Category.assoc _ _ _)).trans (Category.assoc _ _ _)
    have h7 : ∀ b', b' = W.left.homOfLE hle ≫ (η.chart.eta ≫ e.hom.left) ≫
        (fst (𝔸((ConeComplex.mk _ hK).rays c; 𝐒).asOver 𝐒) (splitTorusOver 𝐒 (Fin m)).X).left →
        IsPullback (f.left ∣_ (η.chart.V ⊓ O)) q₄ b' (Δ.toricMap c).left := by
      rintro _ rfl
      exact h4
    exact h7 _ h6

/-- Let `f` realize the subdivision `Δ` over `W`. Every point `z` of a cell `c` has an open
neighbourhood `O` meeting only faces of `c`, with a smooth morphism over the complex numbers to the
affine space on the rays of `c` whose coordinate hyperplanes pull back to the boundary components, and
along which `f` is the pullback of the toric morphism of `Δ` at `c`. -/
theorem RealizesSubdivision.exists_coordinates {W V : Over 𝐒}
    [IsIntegral W.left] [IsSeparated W.hom] [LocallyOfFiniteType W.hom] [QuasiCompact W.hom]
    [IsIntegral V.left] [IsSeparated V.hom] [LocallyOfFiniteType V.hom] [QuasiCompact V.hom]
    {U : W.left.Opens} {hK : (toroidalBoundaryComplex W.left (U : Set W.left)).IsRegular}
    {Δ : (ConeComplex.mk _ hK).Subdivision} {f : V ⟶ W} (hf : RealizesSubdivision W V U hK Δ f)
    [∀ c, Fintype ((ConeComplex.mk _ hK).rays c)] {z : W.left} {c : (ConeComplex.mk _ hK).Cell}
    (hz : z ∈ toroidalBoundaryComplex.carrier c) : ∃ (O : W.left.Opens) (_ : z ∈ O)
      (b : O.toScheme ⟶ 𝔸((ConeComplex.mk _ hK).rays c; 𝐒)) (_ : Smooth b),
      (∀ x ∈ O, ∀ d : (ConeComplex.mk _ hK).Cell, x ∈ toroidalBoundaryComplex.carrier d →
        (ConeComplex.mk _ hK).faceLE d c) ∧
      b ≫ (𝔸((ConeComplex.mk _ hK).rays c; 𝐒) ↘ 𝐒) = O.ι ≫ W.hom ∧
      (∀ (r : (ConeComplex.mk _ hK).rays c) (x : O.toScheme),
        b x ∈ (𝔸((ConeComplex.mk _ hK).rays c; 𝐒)).zeroLocus (U := ⊤) {AffineSpace.coord 𝐒 r} ↔
          O.ι x ∈ toroidalBoundaryComplex.component r.1) ∧
      ∃ q, IsPullback (f.left ∣_ O) q b (Δ.toricMap c).left := by
  have := hK.finite_ray
  obtain ⟨p, hp, hpc, hpz⟩ := exists_closed_point_carrier W.hom hz
  obtain ⟨d, η, m, e, hd, -, hO, -, hcoord, hq⟩ := hf.exists_good_chart p hpc
  obtain rfl : d = c := toroidalBoundaryComplex.eq_of_mem_carrier hd hp
  obtain ⟨hbs, hb⟩ := smooth_chart_coordinates η e
  have hzV : z ∈ η.chart.V := by
    obtain ⟨y, hy, rfl⟩ := mem_closure_iff.1 hpz _ η.chart.V.isOpen η.chart.p_mem_V
    exact hy
  exact ⟨η.chart.V, hzV, _, hbs, hO, hb, hcoord, hq⟩

end HodgeAtoms
