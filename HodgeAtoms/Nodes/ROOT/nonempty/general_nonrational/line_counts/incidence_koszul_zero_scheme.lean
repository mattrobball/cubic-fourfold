module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_koszul_section
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_ideal_on_chart
public import StacksFrontier.AlgebraicGeometry.RegularSectionSequence.Basic
import StacksFrontier.AlgebraicGeometry.Chow.ZeroSchemePullback.FiniteLocallyFree
import StacksFrontier.Topology.Sheaves.Modules.FiniteLocallyFreePresentation
import TauCeti.AlgebraicGeometry.IdealSheaf.Locality
import TauCeti.AlgebraicGeometry.IdealSheaf.Affine
import TauCeti.AlgebraicGeometry.Modules.Sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_global_section.api

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace HodgeAtoms

/-- On each standard chart of `P^a × P^b`, the inverse image of the zero scheme of the Koszul
section agrees with the inverse image of the incidence zero ideal. -/
theorem incidenceKoszulSection_zeroScheme_comap_pairChart (a b : ℕ)
    (F : MvPolynomial (Fin 6) ℂ)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (M : Matrix (Fin (a + 1)) (Fin 6) ℂ) (N : Matrix (Fin (b + 1)) (Fin 6) ℂ)
    (s : Fin (a + 1)) (t : Fin (b + 1)) :
    (Stacks.RegularSectionSequence.zeroScheme
      (pullback (standardProjectiveO1 a).1.hom (standardProjectiveO1 b).1.hom)
      (bidegreeKoszulModule a b)
      (incidenceKoszulSection a b F hhom M N)).comap (pairChart a b s t) =
    (incidenceZeroIdeal a b F hhom M N).comap (pairChart a b s t) := by
  classical
  let W := pullback (standardProjectiveO1 a).1.hom (standardProjectiveO1 b).1.hom
  let K := bidegreeKoszulModule a b
  let A := pairChartRing a b s t
  let j := pairChart a b s t
  let U : W.affineOpens :=
    ⟨incidenceChartOpen a b s t, incidenceChartOpen_isAffineOpen a b s t⟩
  let S := incidenceKoszulSection a b F hhom M N
  let Z := Stacks.RegularSectionSequence.zeroScheme W K S
  let bcoeff : Fin 4 → A := fun k =>
    binCoeff a b F A
      (fun ι => algebraMap ℂ A (incidenceX0 a b M N ι))
      (fun p => pairChartInclLeft a b s t (chartCoord a s p))
      (fun q => pairChartInclRight a b s t (chartCoord b t q)) (k : ℕ)
  -- A basis of the Koszul module over the chart, transported from the expression module.
  let e := eqToIso (incidenceKoszulModule_expr_eq a b)
  let eLin : Γ(K, U.val) ≃ₗ[Γ(W, U.val)] Γ(incidenceKoszulExprModule a b, U.val) :=
    LinearEquiv.ofBijective (Scheme.Modules.Hom.appₗ e.hom U.val)
      (by
        have h := incidence_bijective_app_of_iso e U.val
        have h' : Function.Bijective (fun x : Γ(K, U.val) =>
            (Scheme.Modules.Hom.appₗ e.hom U.val) x) := by
          simpa only [Scheme.Modules.Hom.appₗ_apply] using h
        exact h')
  have heLin_apply (x : Γ(K, U.val)) :
      eLin x = e.hom.app U.val x := by
    dsimp only [eLin]
    rw [LinearEquiv.ofBijective_apply, Scheme.Modules.Hom.appₗ_apply]
  let bK : Module.Basis incidenceKoszulIndex Γ(W, U.val) Γ(K, U.val) :=
    (incidenceKoszulBasis a b s t).map eLin.symm
  have hcoord (i : incidenceKoszulIndex) :
      bK.coord i (K.presheaf.map (homOfLE (le_top : U.val ≤ ⊤)).op S) =
        (incidenceKoszulBasis a b s t).coord i
          ((incidenceKoszulExprModule a b).presheaf.map
            (homOfLE (le_top : incidenceChartOpen a b s t ≤ ⊤)).op
            (incidenceKoszulSectionExpr a b F hhom M N)) := by
    have hE :
        eLin (K.presheaf.map (homOfLE (le_top : U.val ≤ ⊤)).op S) =
          (incidenceKoszulExprModule a b).presheaf.map
            (homOfLE (le_top : incidenceChartOpen a b s t ≤ ⊤)).op
            (incidenceKoszulSectionExpr a b F hhom M N) := by
      rw [heLin_apply]
      rw [Scheme.Modules.Hom.naturality_apply e.hom
          (homOfLE (le_top : U.val ≤ ⊤)) S]
      dsimp only [e, S]
      rw [incidenceKoszulSection_hom a b F hhom M N]
    dsimp only [bK]
    rw [Module.Basis.coord_apply, Module.Basis.coord_apply, Module.Basis.map_repr]
    simp only [LinearEquiv.trans_apply, LinearEquiv.symm_symm]
    rw [hE]
  have hspan_basis :
      Ideal.span (Set.range fun i : incidenceKoszulIndex =>
        bK.coord i (K.presheaf.map (homOfLE (le_top : U.val ≤ ⊤)).op S)) =
      Ideal.span (Set.range fun k : Fin 4 =>
        incidenceChartRingHom a b s t (bcoeff k)) := by
    apply congrArg Ideal.span
    apply Set.Subset.antisymm
    · rintro _ ⟨i, rfl⟩
      simp only [hcoord i]
      obtain ⟨k, hk⟩ := incidenceKoszulBasis_coord_cases a b F hhom M N s t i
      exact ⟨k, by simpa only [bcoeff, A] using hk.symm⟩
    · rintro _ ⟨k, rfl⟩
      obtain ⟨i, hi⟩ := incidenceKoszulBasis_coord_exists_index a b F hhom M N s t k
      refine ⟨i, ?_⟩
      simp only [hcoord i]
      simpa only [bcoeff, A] using hi
  -- The ideal of the zero scheme on the chart open.
  have hidealU : Z.ideal U =
      Ideal.span (Set.range fun k : Fin 4 =>
        incidenceChartRingHom a b s t (bcoeff k)) := by
    have hrank : Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank K 4 :=
      bidegreeKoszulModule_rank_four a b
    have hfp : K.IsFinitePresentation :=
      Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.isFinitePresentation
        K 4
    have : K.IsFinitePresentation := hfp
    rw [Stacks.RegularSectionSequence.zeroScheme_ideal_eq_span_coord K S U bK]
    exact hspan_basis
  -- The pullback to the chart is given by the coordinates of the section.
  let g : Γ(Spec (CommRingCat.of A), ⊤) →+* Γ(W, U.val) :=
    (j.appIso ⊤).inv.hom
  let h : A →+* Γ(Spec (CommRingCat.of A), ⊤) :=
    (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom
  have hx (r : A) : incidenceChartRingHom a b s t r = g (h r) := by
    rw [incidenceChartRingHom_def]
    rfl
  have hg_bij : Function.Bijective g := by
    exact ConcreteCategory.bijective_of_isIso (j.appIso ⊤).inv
  have hleft_ideal :
      (Z.comap j).ideal ⟨⊤, isAffineOpen_top (Spec (CommRingCat.of A))⟩ =
        (Ideal.span (Set.range bcoeff)).map h := by
    rw [AlgebraicGeometry.Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion]
    change (Z.ideal U).comap g = (Ideal.span (Set.range bcoeff)).map h
    rw [hidealU]
    simp only [hx]
    change Ideal.comap g (Ideal.span (Set.range fun k : Fin 4 => g (h (bcoeff k)))) =
      Ideal.map h (Ideal.span (Set.range bcoeff))
    have hrange1 : (Set.range fun k : Fin 4 => g (h (bcoeff k))) =
        g '' (Set.range fun k : Fin 4 => h (bcoeff k)) := by
      ext y
      constructor
      · rintro ⟨k, rfl⟩
        exact ⟨h (bcoeff k), ⟨k, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
        exact ⟨k, rfl⟩
    have hrange2 : (Set.range fun k : Fin 4 => h (bcoeff k)) =
        h '' (Set.range bcoeff) := by
      ext y
      constructor
      · rintro ⟨k, rfl⟩
        exact ⟨bcoeff k, ⟨k, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
        exact ⟨k, rfl⟩
    calc
      Ideal.comap g (Ideal.span (Set.range fun k : Fin 4 => g (h (bcoeff k))))
          = Ideal.comap g (Ideal.map g
              (Ideal.span (Set.range fun k : Fin 4 => h (bcoeff k)))) := by
            rw [Ideal.map_span, hrange1]
      _ = Ideal.span (Set.range fun k : Fin 4 => h (bcoeff k)) := by
            rw [Ideal.comap_map_of_bijective g hg_bij]
      _ = Ideal.map h (Ideal.span (Set.range bcoeff)) := by
            rw [Ideal.map_span, hrange2]
  have hbcoeff_eq : bcoeff = fun k : Fin 4 =>
      binCoeff a b F (pairChartRing a b s t)
        (fun ι => algebraMap ℂ (pairChartRing a b s t)
          (Sum.elim (fun q : Fin (a + 1) × Fin 6 => M q.1 q.2)
            (fun q : Fin (b + 1) × Fin 6 => N q.1 q.2) ι))
        (fun p => pairChartInclLeft a b s t (chartCoord a s p))
        (fun q => pairChartInclRight a b s t (chartCoord b t q)) k := by
    funext k
    dsimp only [bcoeff, A]
    simp only [incidenceX0_eq]
  have hchart : Z.comap j = (incidenceZeroIdeal a b F hhom M N).comap j := by
    rw [incidenceIdeal_comap_pairChart a b F hhom M N s t]
    apply AlgebraicGeometry.Scheme.IdealSheafData.ext_of_isAffine
    rw [hleft_ideal, hbcoeff_eq]
    simp only [AlgebraicGeometry.Scheme.IdealSheafData.ofIdealTop_ideal, homOfLE_refl,
      op_id, CategoryTheory.Functor.map_id, CommRingCat.hom_id, Ideal.map_id]
    rfl
  exact hchart

/-- The zero scheme of the global Koszul section is the incidence zero scheme. -/
theorem incidenceKoszulSection_zeroScheme_eq (a b : ℕ)
    (F : MvPolynomial (Fin 6) ℂ)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (M : Matrix (Fin (a + 1)) (Fin 6) ℂ) (N : Matrix (Fin (b + 1)) (Fin 6) ℂ) :
    Stacks.RegularSectionSequence.zeroScheme
      (pullback (standardProjectiveO1 a).1.hom (standardProjectiveO1 b).1.hom)
      (bidegreeKoszulModule a b)
      (incidenceKoszulSection a b F hhom M N) =
    incidenceZeroIdeal a b F hhom M N := by
  classical
  refine AlgebraicGeometry.Scheme.IdealSheafData.ext_of_comap_iSup_opensRange_eq_top
    (fun p : Fin (a + 1) × Fin (b + 1) => pairChart a b p.1 p.2) ?_ ?_
  · ext x
    simp [Scheme.Hom.opensRange, pairChart_iUnion_range]
  · intro p
    exact incidenceKoszulSection_zeroScheme_comap_pairChart a b F hhom M N p.1 p.2

end HodgeAtoms
