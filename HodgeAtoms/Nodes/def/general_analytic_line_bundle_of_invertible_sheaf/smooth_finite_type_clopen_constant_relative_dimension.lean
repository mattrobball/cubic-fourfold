module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Basic.Complex.Basic
public import Hironaka.Scheme.Snc.RelativeDimensionConstant
public import Hironaka.Scheme.Snc.RelativeDimension
public import Hironaka.Scheme.IdealSheaf.Derivative.Pullback

@[expose] public section

open CategoryTheory

/-- A scheme that is smooth and of finite type over `Spec ℂ` is covered by
finitely many pairwise disjoint clopen opens, on each of which it is smooth of
a constant relative dimension. -/
@[blueprint "def.general_analytic_line_bundle_of_invertible_sheaf.smooth_finite_type_clopen_constant_relative_dimension"]
theorem generalAnalyticLineBundle_smoothFiniteTypeClopenConstantRelativeDimension
    (Y : AlgebraicGeometry.Scheme)
    (f : Y ⟶ AlgebraicGeometry.Spec (CommRingCat.of ℂ))
    [AlgebraicGeometry.Smooth f]
    [AlgebraicGeometry.LocallyOfFiniteType f]
    [AlgebraicGeometry.QuasiCompact f] :
    ∃ (n : ℕ) (U : Fin n → Y.Opens) (d : Fin n → ℕ),
      (∀ i, IsClopen (U i).carrier) ∧
        (Pairwise fun i j => Disjoint (U i).carrier (U j).carrier) ∧
        ((⋃ i, (U i).carrier) = Set.univ) ∧
        (∀ i, AlgebraicGeometry.SmoothOfRelativeDimension (d i)
          ((U i).ι ≫ f)) := by
  classical
  have : CompactSpace (AlgebraicGeometry.Spec (CommRingCat.of ℂ)) := inferInstance
  have : CompactSpace Y :=
    AlgebraicGeometry.QuasiCompact.compactSpace_of_compactSpace f
  have hdim : IsLocallyConstant (AlgebraicGeometry.dimCount f) :=
    AlgebraicGeometry.isLocallyConstant_dimCount f
  have hfinite : (Set.range (AlgebraicGeometry.dimCount f)).Finite :=
    hdim.range_finite
  let α := {v : WithBot ℕ∞ // v ∈ Set.range (AlgebraicGeometry.dimCount f)}
  have : Finite α := hfinite.to_subtype
  let : Fintype α := Fintype.ofFinite α
  let n := Fintype.card α
  let e : α ≃ Fin n := Fintype.equivFin α
  have hvalue (a : α) : ∃ m : ℕ, a.1 = (m : WithBot ℕ∞) := by
    rcases a.2 with ⟨y, hy⟩
    obtain ⟨V, hV, hyV, m, hstd⟩ :=
      AlgebraicGeometry.exists_affineOpen_isStandardSmoothOfRelativeDimension' f y
    have hm :=
      AlgebraicGeometry.ringKrullDim_stalk_add_trdeg_of_isStandardSmoothOfRelativeDimension
        f m hV hyV hstd
    exact ⟨m, hy.symm.trans hm⟩
  let d : Fin n → ℕ := fun i => Classical.choose (hvalue (e.symm i))
  let U : Fin n → Y.Opens := fun i =>
    ⟨{y | AlgebraicGeometry.dimCount f y = (e.symm i).1},
      hdim.isOpen_fiber (e.symm i).1⟩
  have hdvalue (i : Fin n) :
      (e.symm i).1 = (d i : WithBot ℕ∞) :=
    Classical.choose_spec (hvalue (e.symm i))
  have hdimRestrict (V : Y.Opens) (x : V) :
      AlgebraicGeometry.dimCount (V.ι ≫ f) x = AlgebraicGeometry.dimCount f x.1 := by
    let xS : V.toScheme := x
    let := (V.ι ≫ f).stalkAlgebra xS
    let := f.stalkAlgebra x.1
    have : IsLocalRing (Y.presheaf.stalk x.1) := inferInstance
    let : IsLocalRing (V.toScheme.presheaf.stalk xS) :=
      (V.stalkIso x).commRingCatIsoToRingEquiv.symm.isLocalRing
    let eR := (V.stalkIso x).commRingCatIsoToRingEquiv
    have he : ∀ a : ℂ,
        eR (algebraMap ℂ (V.toScheme.presheaf.stalk xS) a) =
          algebraMap ℂ (Y.presheaf.stalk x.1) a := by
      intro a
      have h := congrArg
        (fun φ : ℂ →+* V.toScheme.presheaf.stalk xS => φ a)
        (AlgebraicGeometry.Scheme.Hom.stalkMap_comp_algebraMap_stalkAlgebra f V.ι xS)
      change (V.ι.stalkMap xS).hom
          (algebraMap ℂ (Y.presheaf.stalk x.1) a) =
        algebraMap ℂ (V.toScheme.presheaf.stalk xS) a at h
      calc
        eR (algebraMap ℂ (V.toScheme.presheaf.stalk xS) a) =
            eR ((V.ι.stalkMap xS).hom
              (algebraMap ℂ (Y.presheaf.stalk x.1) a)) :=
          congrArg eR h.symm
        _ = algebraMap ℂ (Y.presheaf.stalk x.1) a := by
          dsimp [eR]
          rw [← V.stalkIso_inv]
          change ((V.stalkIso x).inv ≫ (V.stalkIso x).hom)
            (algebraMap ℂ (Y.presheaf.stalk x.1) a) = _
          rw [Iso.inv_hom_id]
          rfl
    let eA := AlgEquiv.ofRingEquiv (e := eR) he
    simp only [AlgebraicGeometry.dimCount]
    rw [ringKrullDim_eq_of_ringEquiv eR]
    have hres := IsLocalRing.ResidueField.mapAlgEquiv eA
    rw [hres.trdeg_eq]
  have hrel (i : Fin n) :
      AlgebraicGeometry.SmoothOfRelativeDimension (d i) ((U i).ι ≫ f) := by
    apply AlgebraicGeometry.smoothOfRelativeDimension_of_forall_exists_affineOpen
    intro x
    obtain ⟨V, hV, hxV, m, hstd⟩ :=
      AlgebraicGeometry.exists_affineOpen_isStandardSmoothOfRelativeDimension'
        ((U i).ι ≫ f) x
    have hm :=
      AlgebraicGeometry.ringKrullDim_stalk_add_trdeg_of_isStandardSmoothOfRelativeDimension
        ((U i).ι ≫ f) m hV hxV hstd
    have hcast : (m : WithBot ℕ∞) = (d i : WithBot ℕ∞) := by
      calc
        (m : WithBot ℕ∞) =
            AlgebraicGeometry.dimCount ((U i).ι ≫ f) x := hm.symm
        _ = AlgebraicGeometry.dimCount f x.1 := hdimRestrict (U i) x
        _ = (e.symm i).1 := by exact x.2
        _ = (d i : WithBot ℕ∞) := hdvalue i
    have hmn : m = d i := by exact_mod_cast hcast
    subst m
    exact ⟨V, hV, hxV, hstd⟩
  refine ⟨n, U, d, ?_, ?_, ?_, ?_⟩
  · intro i
    exact hdim.isClopen_fiber (e.symm i).1
  · intro i j hij
    apply Set.disjoint_left.mpr
    intro y hyi hyj
    have heq : (e.symm i).1 = (e.symm j).1 := hyi.symm.trans hyj
    have hijeq : i = j := e.symm.injective (Subtype.ext heq)
    exact hij hijeq
  · apply Set.eq_univ_iff_forall.mpr
    intro y
    obtain ⟨i, hi⟩ := e.symm.surjective
      ⟨AlgebraicGeometry.dimCount f y, ⟨y, rfl⟩⟩
    exact Set.mem_iUnion.mpr ⟨i, (congrArg Subtype.val hi).symm⟩
  · exact hrel
