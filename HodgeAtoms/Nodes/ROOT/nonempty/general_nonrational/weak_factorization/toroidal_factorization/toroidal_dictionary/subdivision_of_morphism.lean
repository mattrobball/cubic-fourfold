module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toroidal_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realizes_subdivision
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.projective_subdivision
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.boundary_complex_regular
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.subdivision_of_morphism.local_subdivision_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.subdivision_of_morphism.chart_local_subdivision
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.subdivision_of_morphism.local_subdivision_fan_eq_on_overlap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.subdivision_of_morphism.local_subdivision_face_compat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.subdivision_of_morphism.projective_subdivision_of_realizes
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.subdivision.toric_map.api
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.Topology.JacobsonSpace
import StacksFrontier.AlgebraicGeometry.RestrictIso
import TauCeti.Geometry.Convex.Cone.Basis
import TauCeti.Geometry.Toric.Algebraic.Fan.Basic
public import Hironaka.Scheme.ProjectiveBundle.Defs
public import TauCeti.Geometry.Toric.Algebraic.Regular

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
  CartesianMonoidalCategory

local notation "𝐒" => Spec (CommRingCat.of ℂ)

namespace HodgeAtoms

/-- A proper birational toroidal morphism between complete nonsingular toroidal embeddings
without self-intersection realizes a subdivision with regular cell fans. When the morphism is
projective, the same subdivision is projective. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.subdivision_of_morphism"]
theorem subdivisionOfMorphism {W₁ W₂ : Over 𝐒}
    [IsIntegral W₁.left] [IsProper W₁.hom] [IsIntegral W₂.left] [IsProper W₂.hom]
    {U₁ : W₁.left.Opens} {U₂ : W₂.left.Opens}
    (h₁ : IsNonsingularToroidalEmbedding W₁ U₁) (h₂ : IsNonsingularToroidalEmbedding W₂ U₂)
    (hD₁ : ∀ r : (toroidalBoundaryComplex W₁.left (U₁ : Set W₁.left)).Ray,
      Smooth (reducedClosedSubschemeι
        ⟨toroidalBoundaryComplex.component r, (toroidalBoundaryComplex.component r).isClosed⟩ ≫ W₁.hom))
    (hD₂ : ∀ r : (toroidalBoundaryComplex W₂.left (U₂ : Set W₂.left)).Ray,
      Smooth (reducedClosedSubschemeι
        ⟨toroidalBoundaryComplex.component r, (toroidalBoundaryComplex.component r).isClosed⟩ ≫ W₂.hom))
    (f : W₁ ⟶ W₂) (hf : IsToroidalMorphism U₁ U₂ f) :
    ∃ (hK : (toroidalBoundaryComplex W₂.left (U₂ : Set W₂.left)).IsRegular)
      (Δ : (ConeComplex.mk _ hK).Subdivision),
      RealizesSubdivision W₂ W₁ U₂ hK Δ f ∧ (∀ c, (Δ.fan c).IsRegular) ∧
        (IsGrothendieckProjective f.left → Δ.IsProjective) := by
  classical
  have : Smooth W₁.hom := h₁.2
  have : Smooth W₂.hom := h₂.2
  have : IsProper f.left := hf.2.2.1
  have hK : (toroidalBoundaryComplex W₂.left (U₂ : Set W₂.left)).IsRegular :=
    toroidalBoundaryComplex_isRegular W₂ U₂ h₂.1
  refine ⟨hK, ?_⟩
  let K : ConeComplex.{0} := ConeComplex.mk _ hK
  have : Finite (toroidalBoundaryComplex W₂.left (U₂ : Set W₂.left)).Ray := hK.finite_ray
  have : JacobsonSpace W₂.left :=
    AlgebraicGeometry.LocallyOfFiniteType.jacobsonSpace W₂.hom
  have exists_closed_of_closed_inter_open : ∀ {F O : Set W₂.left},
      IsClosed F → IsOpen O → (F ∩ O).Nonempty →
      ∃ x ∈ F ∩ O, IsClosed ({x} : Set W₂.left) := by
    intro F O hF hO ⟨y, hyF, hyO⟩
    have hcl : y ∈ closure (F ∩ closedPoints W₂.left) := by
      rwa [JacobsonSpace.closure_inter_closedPoints hF]
    obtain ⟨x, hxO, hxF, hxcp⟩ := mem_closure_iff.mp hcl O hO hyO
    exact ⟨x, ⟨hxF, hxO⟩, hxcp⟩
  have carrier_eq_closed_inter_open : ∀ c : K.Cell,
      ∃ (F O : Set W₂.left), IsClosed F ∧ IsOpen O ∧
        toroidalBoundaryComplex.carrier c = F ∩ O := by
    intro c
    refine ⟨closure (toroidalBoundaryComplex.carrier c) ∩
        ⋂ r : (ConeComplex.mk _ hK).rays c, (toroidalBoundaryComplex.component r.1 : Set W₂.left),
      ⋂ r : {r : (toroidalBoundaryComplex W₂.left (U₂ : Set W₂.left)).Ray //
        r ∉ (ConeComplex.mk _ hK).rays c},
        (toroidalBoundaryComplex.component r.1 : Set W₂.left)ᶜ, ?_, ?_, ?_⟩
    · exact isClosed_closure.inter
        (isClosed_iInter fun r => (toroidalBoundaryComplex.component r.1).isClosed)
    · exact isOpen_iInter_of_finite fun r => (toroidalBoundaryComplex.component r.1).isClosed.isOpen_compl
    · refine (toroidalBoundaryComplex.carrier_eq_closure_inter_level c).trans ?_
      ext y
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_compl_iff,
        Subtype.forall]
      constructor
      · rintro ⟨hycl, hylvl⟩
        exact ⟨⟨hycl, fun r hr => (hylvl r).mpr hr⟩, fun r hr hyr => hr ((hylvl r).mp hyr)⟩
      · rintro ⟨⟨hycl, h1⟩, h2⟩
        refine ⟨hycl, fun r => ⟨fun hyr => by_contra fun hr => h2 r hr hyr, fun hr => h1 r hr⟩⟩
  have exists_closed_in_carrier_inter : ∀ (c : K.Cell) {F O : Set W₂.left},
      IsClosed F → IsOpen O →
      (toroidalBoundaryComplex.carrier c ∩ (F ∩ O)).Nonempty →
      ∃ x, x ∈ toroidalBoundaryComplex.carrier c ∧ x ∈ F ∧ x ∈ O ∧
        IsClosed ({x} : Set W₂.left) := by
    rintro c F O hF hO ⟨y, hyc, hyF, hyO⟩
    obtain ⟨Fc, Oc, hFc, hOc, hceq⟩ := carrier_eq_closed_inter_open c
    rw [hceq] at hyc
    obtain ⟨x, ⟨⟨hxFc, hxF⟩, ⟨hxOc, hxO⟩⟩, hxcl⟩ :=
      exists_closed_of_closed_inter_open (hFc.inter hF) (hOc.inter hO)
        ⟨y, ⟨hyc.1, hyF⟩, ⟨hyc.2, hyO⟩⟩
    exact ⟨x, by rw [hceq]; exact ⟨hxFc, hxOc⟩, hxF, hxO, hxcl⟩
  -- Pick a canonical closed point in each cell `c`.
  have cellPt_spec : ∀ c : K.Cell,
      ∃ p : W₂.left, p ∈ toroidalBoundaryComplex.carrier c ∧ IsClosed ({p} : Set W₂.left) := by
    intro c
    obtain ⟨y, hy⟩ := toroidalBoundaryComplex.carrier_nonempty c
    obtain ⟨p, hpc, -, -, hpcl⟩ :=
      exists_closed_in_carrier_inter c isClosed_univ isOpen_univ ⟨y, hy, trivial, trivial⟩
    exact ⟨p, hpc, hpcl⟩
  let cellPt : K.Cell → W₂.left := fun c => (cellPt_spec c).choose
  have cellPt_mem : ∀ c, cellPt c ∈ toroidalBoundaryComplex.carrier c :=
    fun c => (cellPt_spec c).choose_spec.1
  have cellPt_closed : ∀ c, IsClosed ({cellPt c} : Set W₂.left) :=
    fun c => (cellPt_spec c).choose_spec.2
  -- Pick a chart-local subdivision fan and model at every closed point `p` of every cell `c`.
  let locSpec : ∀ (c : K.Cell) (p : W₂.left),
      IsClosed ({p} : Set W₂.left) → p ∈ toroidalBoundaryComplex.carrier c →
      ∃ (Φ : TauCeti.Toric.Fan (K.cellLattice c)),
        Φ.support = (PointedCone.positive ℝ (K.rays c → ℝ) : Set _) ∧
        Φ.IsRegular ∧
        letI : Fintype ((ConeComplex.mk _ hK).rays c) := Fintype.ofFinite _
        Nonempty (LocalSubdivisionChart W₂ W₁ U₂ hK c p Φ f) := by
    intro c p hp hpc
    let : Fintype ((ConeComplex.mk _ hK).rays c) := Fintype.ofFinite _
    exact chartLocalSubdivision h₁ h₂ hD₁ hD₂ hK f hf c p hp hpc
  let locFan : ∀ (c : K.Cell) (p : W₂.left),
      IsClosed ({p} : Set W₂.left) → p ∈ toroidalBoundaryComplex.carrier c →
      TauCeti.Toric.Fan (K.cellLattice c) :=
    fun c p hp hpc => (locSpec c p hp hpc).choose
  have locFan_support : ∀ (c : K.Cell) (p : W₂.left) (hp : IsClosed ({p} : Set W₂.left))
      (hpc : p ∈ toroidalBoundaryComplex.carrier c),
      (locFan c p hp hpc).support = (PointedCone.positive ℝ (K.rays c → ℝ) : Set _) :=
    fun c p hp hpc => (locSpec c p hp hpc).choose_spec.1
  have locFan_regular : ∀ (c : K.Cell) (p : W₂.left) (hp : IsClosed ({p} : Set W₂.left))
      (hpc : p ∈ toroidalBoundaryComplex.carrier c),
      (locFan c p hp hpc).IsRegular :=
    fun c p hp hpc => (locSpec c p hp hpc).choose_spec.2.1
  let locChart : ∀ (c : K.Cell) (p : W₂.left) (hp : IsClosed ({p} : Set W₂.left))
      (hpc : p ∈ toroidalBoundaryComplex.carrier c),
      letI : Fintype ((ConeComplex.mk _ hK).rays c) := Fintype.ofFinite _
      LocalSubdivisionChart W₂ W₁ U₂ hK c p (locFan c p hp hpc) f :=
    fun c p hp hpc => (locSpec c p hp hpc).choose_spec.2.2.some
  -- Because each cell stratum is connected, `locFan` is independent of the closed point `p ∈ c`.
  let baseFan : ∀ c : K.Cell, TauCeti.Toric.Fan (K.cellLattice c) :=
    fun c => locFan c (cellPt c) (cellPt_closed c) (cellPt_mem c)
  have locFan_eq_base : ∀ (c : K.Cell) (p : W₂.left) (hp : IsClosed ({p} : Set W₂.left))
      (hpc : p ∈ toroidalBoundaryComplex.carrier c),
      locFan c p hp hpc = baseFan c := by
    intro c
    let : Fintype ((ConeComplex.mk _ hK).rays c) := Fintype.ofFinite _
    let S₁ : Set W₂.left := ⋃ (p : {p : W₂.left // IsClosed ({p} : Set W₂.left) ∧
        p ∈ toroidalBoundaryComplex.carrier c}) (_ : locFan c p.1 p.2.1 p.2.2 = baseFan c),
      ((locChart c p.1 p.2.1 p.2.2).η.chart.V : Set W₂.left)
    let S₂ : Set W₂.left := ⋃ (p : {p : W₂.left // IsClosed ({p} : Set W₂.left) ∧
        p ∈ toroidalBoundaryComplex.carrier c}) (_ : locFan c p.1 p.2.1 p.2.2 ≠ baseFan c),
      ((locChart c p.1 p.2.1 p.2.2).η.chart.V : Set W₂.left)
    have hS₁_open : IsOpen S₁ :=
      isOpen_iUnion fun p => isOpen_iUnion fun _ => (locChart c p.1 p.2.1 p.2.2).η.chart.V.isOpen
    have hS₂_open : IsOpen S₂ :=
      isOpen_iUnion fun p => isOpen_iUnion fun _ => (locChart c p.1 p.2.1 p.2.2).η.chart.V.isOpen
    have hcover : toroidalBoundaryComplex.carrier c ⊆ S₁ ∪ S₂ := by
      intro y hyc
      by_contra hnot
      obtain ⟨q, hqc, hqnot, -, hqcl⟩ :=
        exists_closed_in_carrier_inter c (hS₁_open.union hS₂_open).isClosed_compl isOpen_univ
          ⟨y, hyc, hnot, trivial⟩
      apply hqnot
      by_cases heq : locFan c q hqcl hqc = baseFan c
      · exact Or.inl (Set.mem_iUnion₂.mpr ⟨⟨q, hqcl, hqc⟩, heq,
          (locChart c q hqcl hqc).η.chart.p_mem_V⟩)
      · exact Or.inr (Set.mem_iUnion₂.mpr ⟨⟨q, hqcl, hqc⟩, heq,
          (locChart c q hqcl hqc).η.chart.p_mem_V⟩)
    have hne₁ : (toroidalBoundaryComplex.carrier c ∩ S₁).Nonempty := by
      refine ⟨cellPt c, cellPt_mem c, Set.mem_iUnion₂.mpr
        ⟨⟨cellPt c, cellPt_closed c, cellPt_mem c⟩, rfl,
          (locChart c (cellPt c) (cellPt_closed c) (cellPt_mem c)).η.chart.p_mem_V⟩⟩
    have hpre : _root_.IsPreconnected (toroidalBoundaryComplex.carrier c) := by
      rw [toroidalBoundaryComplex.carrier_eq_connectedComponentIn c (cellPt_mem c)]
      exact isPreconnected_connectedComponentIn
    have hdisj : ¬ (toroidalBoundaryComplex.carrier c ∩ S₂).Nonempty := by
      intro hne₂
      obtain ⟨y, hyc, hy₁, hy₂⟩ := hpre S₁ S₂ hS₁_open hS₂_open hcover hne₁ hne₂
      obtain ⟨p₁, hp₁eq, hyp₁⟩ := Set.mem_iUnion₂.mp hy₁
      obtain ⟨p₂, hp₂ne, hyp₂⟩ := Set.mem_iUnion₂.mp hy₂
      have hopen : IsOpen (((locChart c p₁.1 p₁.2.1 p₁.2.2).η.chart.V : Set W₂.left) ∩
          ((locChart c p₂.1 p₂.2.1 p₂.2.2).η.chart.V : Set W₂.left)) :=
        (locChart c p₁.1 p₁.2.1 p₁.2.2).η.chart.V.isOpen.inter
          (locChart c p₂.1 p₂.2.1 p₂.2.2).η.chart.V.isOpen
      obtain ⟨x, hxc, -, ⟨hx₁, hx₂⟩, hxcl⟩ :=
        exists_closed_in_carrier_inter c isClosed_univ hopen ⟨y, hyc, trivial, hyp₁, hyp₂⟩
      have hfanEq := localSubdivisionFan_eq_on_overlap hK f c p₁.2.1 p₂.2.1 p₁.2.2 p₂.2.2
        (locChart c p₁.1 p₁.2.1 p₁.2.2) (locChart c p₂.1 p₂.2.1 p₂.2.2) hxcl hxc hx₁ hx₂
      exact hp₂ne (hfanEq.symm.trans hp₁eq)
    intro p hp hpc
    by_contra hne
    exact hdisj ⟨p, hpc, Set.mem_iUnion₂.mpr
      ⟨⟨p, hp, hpc⟩, hne, (locChart c p hp hpc).η.chart.p_mem_V⟩⟩
  -- Assemble the subdivision `Δ`.
  let Δ : K.Subdivision :=
    { fan := baseFan
      support_eq := fun c => locFan_support c (cellPt c) (cellPt_closed c) (cellPt_mem c)
      face_compat := by
        intro c d h hdc
        let : Fintype ((ConeComplex.mk _ hK).rays c) := Fintype.ofFinite _
        let : Fintype ((ConeComplex.mk _ hK).rays d) := Fintype.ofFinite _
        let M_c := locChart c (cellPt c) (cellPt_closed c) (cellPt_mem c)
        have hcl : cellPt c ∈ closure (toroidalBoundaryComplex.carrier d) :=
          (toroidalBoundaryComplex.faceLE_iff d c).mp hdc (cellPt_mem c)
        obtain ⟨y, hyV, hyd⟩ := mem_closure_iff.mp hcl _ M_c.η.chart.V.isOpen M_c.η.chart.p_mem_V
        obtain ⟨p_d, hpd_mem, -, hpd_in, hpd_cl⟩ :=
          exists_closed_in_carrier_inter d isClosed_univ M_c.η.chart.V.isOpen
            ⟨y, hyd, trivial, hyV⟩
        have hcompat := localSubdivisionFan_face_compat hK f c d h hdc
          (cellPt_closed c) hpd_cl (cellPt_mem c) hpd_mem M_c
          (locChart d p_d hpd_cl hpd_mem) hpd_in
        rwa [locFan_eq_base d p_d hpd_cl hpd_mem] at hcompat }
  -- Helper: at any closed point `p ∈ carrier c`, `f` has the local chart model for `Δ`.
  have hexists_chart : ∀ p : W₂.left, IsClosed ({p} : Set W₂.left) →
      ∀ c : (toroidalBoundaryComplex W₂.left (U₂ : Set W₂.left)).Cell,
      p ∈ toroidalBoundaryComplex.carrier c →
      letI : Fintype ((ConeComplex.mk _ hK).rays c) := Fintype.ofFinite _
      ∃ (η : ToroidalChartAtPoint W₂ U₂ p) (m : ℕ)
        (_ : topologicalKrullDim W₂.left = (Nat.card ((ConeComplex.mk _ hK).rays c) + m : ℕ))
        (e : η.chart.X.X ≅
          𝔸((ConeComplex.mk _ hK).rays c; 𝐒).asOver 𝐒 ⊗ (splitTorusOver 𝐒 (Fin m)).X),
        (∀ y : η.chart.X.X.left, y ∈ Set.range η.chart.X.embedding.left ↔
          ∀ r, (e.hom ≫ fst _ _).left y ∉
            (𝔸((ConeComplex.mk _ hK).rays c; 𝐒)).zeroLocus (U := ⊤) {AffineSpace.coord 𝐒 r}) ∧
        (∀ (r : (ConeComplex.mk _ hK).rays c) (x : η.chart.V.toScheme),
          (e.hom ≫ fst _ _).left (η.chart.eta x) ∈
            (𝔸((ConeComplex.mk _ hK).rays c; 𝐒)).zeroLocus (U := ⊤) {AffineSpace.coord 𝐒 r} ↔
          η.chart.V.ι x ∈ toroidalBoundaryComplex.component r.1) ∧
        Nonempty (Over.mk (f.left ∣_ η.chart.V) ≅
          Over.mk (pullback.fst (η.chart.eta ≫ e.hom.left)
            (Δ.toricMap c ▷ (splitTorusOver 𝐒 (Fin m)).X).left)) := by
    intro p hp c hpc
    let : Fintype ((ConeComplex.mk _ hK).rays c) := Fintype.ofFinite _
    have hM_cast : ∀ (Φ : TauCeti.Toric.Fan (K.cellLattice c)) (hΦ : Φ = Δ.fan c)
        (M : LocalSubdivisionChart W₂ W₁ U₂ hK c p Φ f),
        Nonempty (LocalSubdivisionChart W₂ W₁ U₂ hK c p (Δ.fan c) f) := by
      rintro Φ rfl M
      exact ⟨M⟩
    obtain ⟨M⟩ := hM_cast _ (locFan_eq_base c p hp hpc) (locChart c p hp hpc)
    refine ⟨M.η, M.m, M.dim_eq, M.e, M.torus_iff, M.coord_iff, ?_⟩
    have hmap : (M.isSubdivision.toFanHom.algebraicMap.asOver 𝐒 ≫
        (TauCeti.Toric.Fan.affineSpaceAlgebraicIso
          (Pi.basisFun ℤ ((ConeComplex.mk _ hK).rays c)) (Δ.fan c).lattice).hom.asOver 𝐒) =
        Δ.toricMap c := by
      ext
      rw [ConeComplex.Subdivision.toricMap_left]
      rfl
    have hpb := M.pullback_iso
    rwa [hmap] at hpb
  -- Over `U₂`, every closed point lies in a cell with no rays, where `Δ.toricMap` is an iso.
  have hiso_U₂ : IsIso (f.left ∣_ U₂) := by
    have hloc_iso : ∀ q : {q : W₂.left // q ∈ U₂ ∧ IsClosed ({q} : Set W₂.left)},
        ∃ V : W₂.left.Opens, q.1 ∈ V ∧ V ≤ U₂ ∧ IsIso (f.left ∣_ V) := by
      rintro ⟨q, hqU, hqcl⟩
      obtain ⟨c, hqc⟩ := toroidalBoundaryComplex.exists_mem_carrier
        (U := (U₂ : Set W₂.left)) q
      let : Fintype ((ConeComplex.mk _ hK).rays c) := Fintype.ofFinite _
      obtain ⟨η, m, -, e, -, -, ⟨ψ⟩⟩ := hexists_chart q hqcl c hqc
      have hempty : IsEmpty ((ConeComplex.mk _ hK).rays c) := by
        refine ⟨fun r => ?_⟩
        have hqr : q ∈ toroidalBoundaryComplex.component r.1 :=
          (toroidalBoundaryComplex.mem_rays_iff_of_mem_carrier c hqc r.1).mp r.2
        exact toroidalBoundaryComplex.component_subset_compl r.1 hqr hqU
      have hfan : Δ.fan c =
          TauCeti.Toric.Fan.affineSpace (Pi.basisFun ℤ ((ConeComplex.mk _ hK).rays c))
            (Δ.fan c).lattice := by
        apply TauCeti.Toric.Fan.ext
        ext σ
        rw [TauCeti.Toric.Fan.mem_affineSpace_cones _ _]
        have hsub : Subsingleton ((ConeComplex.mk _ hK).rays c → ℝ) := inferInstance
        have hσbot : σ = ⊥ := by
          ext v
          simp only [Subsingleton.elim v 0, Submodule.zero_mem]
        have hposbot : PointedCone.hull ℝ (Set.range fun j ↦
            (ConeComplex.mk _ hK).cellLattice c
              (Pi.basisFun ℤ ((ConeComplex.mk _ hK).rays c) j)) = ⊥ := by
          ext v
          simp [Subsingleton.elim v 0]
        rw [hσbot, hposbot]
        constructor
        · intro _; exact .refl _
        · intro _
          have h0 : (0 : (ConeComplex.mk _ hK).rays c → ℝ) ∈ (Δ.fan c).support := by
            rw [Δ.support_eq c, SetLike.mem_coe, PointedCone.mem_positive]
          obtain ⟨τ, hτ, -⟩ := (TauCeti.Toric.Fan.mem_support (Δ.fan c)).mp h0
          exact (Δ.fan c).bot_mem hτ
      have key : ∀ (F : TauCeti.Toric.Fan ((ConeComplex.mk _ hK).cellLattice c))
          (hi : TauCeti.Toric.IsIntegralLattice ((ConeComplex.mk _ hK).cellLattice c))
          (hF : F = TauCeti.Toric.Fan.affineSpace
            (Pi.basisFun ℤ ((ConeComplex.mk _ hK).rays c)) hi)
          (h : F.IsSubdivision (TauCeti.Toric.Fan.affineSpace
            (Pi.basisFun ℤ ((ConeComplex.mk _ hK).rays c)) hi)),
          IsIso h.toFanHom.algebraicMap := by
        rintro F hi rfl h
        have hto : h.toFanHom = TauCeti.Toric.FanHom.id _ := by
          apply TauCeti.Toric.FanHom.ext
          rw [TauCeti.Toric.Fan.IsSubdivision.toFanHom_latticeMap,
            TauCeti.Toric.FanHom.id_latticeMap]
        rw [hto, TauCeti.Toric.FanHom.algebraicMap_id]
        infer_instance
      have : IsIso (Δ.toricMap c).left := by
        rw [ConeComplex.Subdivision.toricMap_left]
        exact @IsIso.comp_isIso _ _ _ _ _ _ _
          (key (Δ.fan c) (Δ.fan c).lattice hfan (Δ.isSubdivision_affineSpace c))
          (Iso.isIso_hom _)
      have : IsIso (Δ.toricMap c) := by
        refine ⟨⟨Over.homMk (asIso (Δ.toricMap c).left).inv ?_, ?_, ?_⟩⟩
        · calc (asIso (Δ.toricMap c).left).inv ≫
                ((Δ.fan c).algebraicRealization.asOver 𝐒).hom
              = (asIso (Δ.toricMap c).left).inv ≫ ((asIso (Δ.toricMap c).left).hom ≫
                  (𝔸((ConeComplex.mk _ hK).rays c; 𝐒).asOver 𝐒).hom) := by
                congr 1; exact (Δ.toricMap c).w.symm
            _ = (𝔸((ConeComplex.mk _ hK).rays c; 𝐒).asOver 𝐒).hom := by
                rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
        · ext; simp
        · ext; simp
      have : IsIso (Δ.toricMap c ▷ (splitTorusOver 𝐒 (Fin m)).X).left :=
        Functor.map_isIso (Over.forget 𝐒) (Δ.toricMap c ▷ (splitTorusOver 𝐒 (Fin m)).X)
      have : IsIso (pullback.fst (η.chart.eta ≫ e.hom.left)
          (Δ.toricMap c ▷ (splitTorusOver 𝐒 (Fin m)).X).left) := inferInstance
      have hfV : IsIso (f.left ∣_ η.chart.V) := by
        have hcomp : f.left ∣_ η.chart.V = ψ.hom.left ≫
            pullback.fst (η.chart.eta ≫ e.hom.left)
              (Δ.toricMap c ▷ (splitTorusOver 𝐒 (Fin m)).X).left := (Over.w ψ.hom).symm
        have : IsIso ψ.hom.left := Functor.map_isIso (Over.forget _) ψ.hom
        rw [hcomp]
        infer_instance
      refine ⟨η.chart.V ⊓ U₂, ⟨η.chart.p_mem_V, hqU⟩, inf_le_right,
        Stacks.RestrictIso.isIso_morphismRestrict_of_le f.left inf_le_left hfV⟩
    let V : {q : W₂.left // q ∈ U₂ ∧ IsClosed ({q} : Set W₂.left)} → W₂.left.Opens :=
      fun q => (hloc_iso q).choose
    apply Stacks.RestrictIso.isIso_morphismRestrict_of_iSup f.left U₂ V
    · apply le_antisymm
      · exact iSup_le fun q => (hloc_iso q).choose_spec.2.1
      · intro y hyU
        by_contra hnot
        have hopen_sup : IsOpen ((⨆ q, V q : W₂.left.Opens) : Set W₂.left) := (⨆ q, V q).isOpen
        obtain ⟨q, ⟨hqnot, hqU⟩, hqcl⟩ :=
          exists_closed_of_closed_inter_open hopen_sup.isClosed_compl U₂.isOpen ⟨y, hnot, hyU⟩
        exact hqnot (TopologicalSpace.Opens.mem_iSup.mpr
          ⟨⟨q, hqU, hqcl⟩, (hloc_iso ⟨q, hqU, hqcl⟩).choose_spec.1⟩)
    · exact fun q => (hloc_iso q).choose_spec.2.2
  have hreal : RealizesSubdivision W₂ W₁ U₂ hK Δ f :=
    { nonsingular := h₂
      smooth_component := hD₂
      isProper := hf.2.2.1
      birational := let ⟨i, hi₁, hi₂, _⟩ := hf.2.2.2; ⟨i, hi₁, hi₂⟩
      isIso_restrict := hiso_U₂
      exists_chart := hexists_chart }
  refine ⟨Δ, hreal, ?_, ?_⟩
  · intro c
    exact locFan_regular c (cellPt c) (cellPt_closed c) (cellPt_mem c)
  · intro hproj
    exact projectiveSubdivision_of_realizes hreal hproj

end HodgeAtoms
