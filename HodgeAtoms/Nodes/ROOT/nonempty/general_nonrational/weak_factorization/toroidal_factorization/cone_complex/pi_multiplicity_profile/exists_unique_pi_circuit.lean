module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Geometry.Convex.Cone.Face.Simplicial
import TauCeti.Geometry.Convex.Cone.Face.Finite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.cobordism.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.cobordism_public.IsPiDependent

/-!
# The circuit of a dependent simplicial cone

A π-dependent simplicial cone in `E × ℝ` has exactly one minimal π-dependent face.
-/

public section

namespace HodgeAtoms

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A cone is π-dependent exactly when its real span contains the vertical unit vector. -/
theorem isPiDependent_iff_mem_span {σ : PointedCone ℝ (E × ℝ)} :
    IsPiDependent σ ↔ ((0, 1) : E × ℝ) ∈ Submodule.span ℝ (σ : Set (E × ℝ)) := by
  rw [isPiDependent_iff]
  constructor
  · intro h
    simp only [Set.InjOn, not_forall] at h
    obtain ⟨x, hx, y, hy, hxy, hne⟩ := h
    have ht : x.2 - y.2 ≠ 0 := fun h0 => hne (Prod.ext hxy (sub_eq_zero.1 h0))
    have hmem : x - y ∈ Submodule.span ℝ (σ : Set (E × ℝ)) :=
      sub_mem (Submodule.subset_span hx) (Submodule.subset_span hy)
    have := Submodule.smul_mem _ (x.2 - y.2)⁻¹ hmem
    have he : (x.2 - y.2)⁻¹ • (x - y) = ((0, 1) : E × ℝ) := by
      ext
      · simp [hxy]
      · simp [ht]
    rwa [he] at this
  · intro h hinj
    obtain ⟨p, hp, n, hn, hpn⟩ := PointedCone.mem_span.1 h
    have h1 : p.1 = n.1 := by
      have := congrArg Prod.fst hpn
      exact sub_eq_zero.1 this.symm
    have := hinj hp hn h1
    simp [this] at hpn

/-- The real spans of two faces of a simplicial cone meet in the real span of their
intersection. -/
theorem span_inf_span_le_of_isFaceOf {V : Type*} [AddCommGroup V] [Module ℝ V]
    {η F G : PointedCone ℝ V} (hη : η.IsSimplicial) (hF : F.IsFaceOf η) (hG : G.IsFaceOf η) :
    Submodule.span ℝ (F : Set V) ⊓ Submodule.span ℝ (G : Set V) ≤
      Submodule.span ℝ ((F ⊓ G : PointedCone ℝ V) : Set V) := by
  obtain ⟨s, -, hs, rfl⟩ := hη
  have hv : LinearIndependent ℝ ((↑) : s → V) := hs.linearIndependent
  have key : ∀ H : PointedCone ℝ V, H.IsFaceOf (PointedCone.hull ℝ s) →
      ∀ x ∈ Submodule.span ℝ (H : Set V), ∃ l ∈ Finsupp.supported ℝ ℝ {a : s | (a : V) ∈ H},
        Finsupp.linearCombination ℝ ((↑) : s → V) l = x := by
    intro H hH x hx
    rw [← Finsupp.mem_span_image_iff_linearCombination]
    refine Submodule.span_le.2 (fun y hy => ?_) hx
    have hy' : y ∈ H := hy
    rw [hH.eq_hull_inter_of_eq_hull rfl] at hy'
    refine Submodule.span_mono ?_ (PointedCone.hull_le_span _ _ hy')
    rintro z ⟨hzs, hzH⟩
    exact ⟨⟨z, hzs⟩, hzH, rfl⟩
  rintro x ⟨hxF, hxG⟩
  obtain ⟨l, hl, hlx⟩ := key F hF x hxF
  obtain ⟨m, hm, hmx⟩ := key G hG x hxG
  obtain rfl : l = m := hv (hlx.trans hmx.symm)
  have hmem : x ∈ Submodule.span ℝ (((↑) : s → V) '' {a : s | (a : V) ∈ F ∧ (a : V) ∈ G}) := by
    rw [Finsupp.mem_span_image_iff_linearCombination]
    exact ⟨l, fun a ha => ⟨hl ha, hm ha⟩, hlx⟩
  refine Submodule.span_mono ?_ hmem
  rintro _ ⟨a, ha, rfl⟩
  exact ha

/-- A π-dependent simplicial cone has exactly one circuit, that is, exactly one minimal
π-dependent face. -/
@[blueprint "exists_unique_pi_circuit"]
theorem existsUnique_piCircuit {η : PointedCone ℝ (E × ℝ)} (hη : η.IsSimplicial)
    (hd : IsPiDependent η) :
    ∃! σ : PointedCone ℝ (E × ℝ), Minimal (fun τ => τ.IsFaceOf η ∧ IsPiDependent τ) σ := by
  have hfin : {τ : PointedCone ℝ (E × ℝ) | τ.IsFaceOf η ∧ IsPiDependent τ}.Finite := by
    obtain ⟨s, hsf, -, hs⟩ := hη
    have : Finite η.Face := PointedCone.FG.finite_face ⟨hsf.toFinset, by simpa using hs⟩
    refine (Set.finite_range fun F : η.Face => F.toPointedCone).subset ?_
    exact fun τ hτ => ⟨⟨τ, hτ.1⟩, rfl⟩
  have hinf : ∀ σ τ : PointedCone ℝ (E × ℝ), σ.IsFaceOf η ∧ IsPiDependent σ →
      τ.IsFaceOf η ∧ IsPiDependent τ → (σ ⊓ τ).IsFaceOf η ∧ IsPiDependent (σ ⊓ τ) := by
    rintro σ τ ⟨hσ, hσd⟩ ⟨hτ, hτd⟩
    refine ⟨hσ.inf_left hτ, ?_⟩
    rw [isPiDependent_iff_mem_span] at hσd hτd ⊢
    exact span_inf_span_le_of_isFaceOf hη hσ hτ ⟨hσd, hτd⟩
  obtain ⟨σ, hσ⟩ := hfin.exists_minimal ⟨η, PointedCone.IsFaceOf.refl η, hd⟩
  refine ⟨σ, hσ, fun τ hτ => ?_⟩
  have h1 : τ ≤ σ ⊓ τ := hτ.2 (hinf σ τ hσ.1 hτ.1) inf_le_right
  have h2 : σ ≤ σ ⊓ τ := hσ.2 (hinf σ τ hσ.1 hτ.1) inf_le_left
  exact le_antisymm (h1.trans inf_le_left) (h2.trans inf_le_right)

end HodgeAtoms
