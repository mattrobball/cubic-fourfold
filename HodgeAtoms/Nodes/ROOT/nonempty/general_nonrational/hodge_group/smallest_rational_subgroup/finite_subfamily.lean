module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_group.smallest_rational_subgroup.finite_subfamily.noetherian_ideal_sum
public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.TensorProduct.Free
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Basis
public import TauCeti.AlgebraicGeometry.GroupScheme.ClosedSubgroup.Criterion
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Scheme

@[expose] public section

universe u v

open CategoryTheory AlgebraicGeometry
open scoped MonObj TensorProduct

/- The rational basis `Module.finBasis ℚ H` and its scalar extension identify real linear
   automorphisms of `ℝ ⊗[ℚ] H` with points of the native general linear group scheme. The final
   factorization equivalence is the universal property of the scheme-theoretic intersections. -/
@[blueprint "ROOT.nonempty.general_nonrational.hodge_group.smallest_rational_subgroup.finite_subfamily"]
theorem exists_finite_nonempty_subfamily_same_intersection
    (H : Type u) [AddCommGroup H] [Module ℚ H] [FiniteDimensional ℚ H]
    (C : Set ((ℝ ⊗[ℚ] H) ≃ₗ[ℝ] (ℝ ⊗[ℚ] H)))
    {J : Type v} [Nonempty J]
    (P : J → TauCeti.ClosedSubgroupScheme
      (TauCeti.GeneralLinear.groupScheme ℚ (Module.finrank ℚ H)))
    (hC : ∀ i c, c ∈ C →
      ∃ q : (Spec (CommRingCat.of ℝ)).asOver (Spec (CommRingCat.of ℚ)) ⟶
          (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).obj
            (Subobject.underlying.obj (P i).val),
        q ≫ (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map
          (Subobject.arrow (P i).val) =
            (TauCeti.GeneralLinear.schemePointsMulEquiv
              (R := ℚ) (n := Module.finrank ℚ H) (A := ℝ)).symm
              ((Algebra.TensorProduct.basis ℝ (Module.finBasis ℚ H)).toGL c)) :
    ∃ s : Finset J, s.Nonempty ∧
      ∀ (T : Over (Spec (CommRingCat.of ℚ)))
          (f : T ⟶ (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).obj
            (TauCeti.GeneralLinear.groupScheme ℚ (Module.finrank ℚ H))),
        (∀ i, ∃ q : T ⟶ (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).obj
            (Subobject.underlying.obj (P i).val),
          q ≫ (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map
            (Subobject.arrow (P i).val) = f) ↔
        (∀ i, i ∈ s → ∃ q : T ⟶ (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).obj
            (Subobject.underlying.obj (P i).val),
          q ≫ (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map
            (Subobject.arrow (P i).val) = f) := by
  classical
  set Rcat := CommRingCat.of (TauCeti.GeneralLinear.coordinateHopfAlgebra ℚ (Module.finrank ℚ H)) with hRcatdef
  have hG : (TauCeti.GeneralLinear.groupScheme ℚ (Module.finrank ℚ H)).X.left = Spec Rcat :=
    TauCeti.GeneralLinear.groupScheme_X_left ℚ (Module.finrank ℚ H)
  set eIso : (TauCeti.GeneralLinear.groupScheme ℚ (Module.finrank ℚ H)).X.left ≅ Spec Rcat := eqToIso hG with heIsodef
  haveI : Algebra.FiniteType ℚ Rcat := inferInstance
  haveI : IsNoetherianRing Rcat := Algebra.FiniteType.isNoetherianRing ℚ Rcat
  have hEx : ∀ i : J, ∃ (Ii : Ideal Rcat) (ei : ((Subobject.underlying.obj (P i).val).X.left ≅ Spec (CommRingCat.of (Rcat ⧸ Ii)))), ((Subobject.arrow (P i).val).hom.hom.left ≫ eIso.hom) = ei.hom ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk Ii)) := by
    intro i
    haveI : IsClosedImmersion ((Subobject.arrow (P i).val).hom.hom.left ≫ eIso.hom) := inferInstance
    exact (IsClosedImmersion.Spec_iff (f := ((Subobject.arrow (P i).val).hom.hom.left ≫ eIso.hom))).mp inferInstance
  choose I e hI using hEx
  obtain ⟨s, hs_ne, hs_eq⟩ := exists_finite_nonempty_iSup_ideal_eq_iSup (R := Rcat) I
  refine ⟨s, hs_ne, ?_⟩
  intro T f
  set arrowOver : ∀ i : J, ((Grp.forget (Over (Spec (CommRingCat.of ℚ)))).obj (Subobject.underlying.obj (P i).val) ⟶ (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).obj (TauCeti.GeneralLinear.groupScheme ℚ (Module.finrank ℚ H))) :=
    fun i ↦ (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).map (Subobject.arrow (P i).val) with harrowdef
  set phi : Rcat ⟶ Scheme.Γ.obj (Opposite.op T.left) := (Scheme.ΓSpecIso Rcat).inv ≫ (f.left ≫ eIso.hom).appTop with hphidef
  have hArrowLeft : ∀ i : J, (arrowOver i).left = (Subobject.arrow (P i).val).hom.hom.left := fun i ↦ rfl
  have hPer : ∀ i : J, (∃ q : T ⟶ (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).obj (Subobject.underlying.obj (P i).val), q ≫ arrowOver i = f) ↔ I i ≤ RingHom.ker phi.hom := by
    intro i
    -- Step A: Over factoring through arrowOver is scheme factoring through its left.
    have hA : (∃ q : T ⟶ (Grp.forget (Over (Spec (CommRingCat.of ℚ)))).obj (Subobject.underlying.obj (P i).val), q ≫ arrowOver i = f) ↔ ∃ h : T.left ⟶ ((Subobject.underlying.obj (P i).val).X.left), h ≫ (Subobject.arrow (P i).val).hom.hom.left = f.left := by
      constructor
      · rintro ⟨q, hq⟩
        refine ⟨q.left, ?_⟩
        have h := congrArg (fun m => m.left) hq
        rwa [Over.comp_left, hArrowLeft i] at h
      · rintro ⟨h, hh⟩
        haveI : IsClosedImmersion ((arrowOver i).left) := by
          rw [hArrowLeft i]
          exact TauCeti.ClosedSubgroupScheme.isClosedImmersion_arrow (P i)
        have hker : (arrowOver i).left.ker ≤ f.left.ker := by
          rw [← hh, hArrowLeft i]
          exact Scheme.Hom.le_ker_comp _ _
        exact ⟨TauCeti.closedImmersionOverLift (arrowOver i) f hker, TauCeti.closedImmersionOverLift_comp _ _ _⟩
    -- Step B: transport along eIso : G.X.left ≅ Spec Rcat.
    have hB : (∃ h : T.left ⟶ ((Subobject.underlying.obj (P i).val).X.left), h ≫ (Subobject.arrow (P i).val).hom.hom.left = f.left) ↔ ∃ h : T.left ⟶ ((Subobject.underlying.obj (P i).val).X.left), h ≫ ((Subobject.arrow (P i).val).hom.hom.left ≫ eIso.hom) = f.left ≫ eIso.hom := by
      constructor
      · rintro ⟨h, hh⟩
        refine ⟨h, ?_⟩
        exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ eIso.hom) hh)
      · rintro ⟨h, hh⟩
        refine ⟨h, ?_⟩
        rw [← Category.assoc] at hh
        have h1 : ((h ≫ (Subobject.arrow (P i).val).hom.hom.left) ≫ eIso.hom) ≫ eIso.inv = h ≫ (Subobject.arrow (P i).val).hom.hom.left :=
          (Category.assoc _ _ _).trans ((congrArg _ (Iso.hom_inv_id eIso)).trans (Category.comp_id _))
        have h2 : (f.left ≫ eIso.hom) ≫ eIso.inv = f.left :=
          (Category.assoc _ _ _).trans ((congrArg _ (Iso.hom_inv_id eIso)).trans (Category.comp_id _))
        have h3 := congrArg (· ≫ eIso.inv) hh
        exact Eq.trans (Eq.symm h1) (Eq.trans h3 h2)
    -- Step C: gS factoring is Spec.map factoring via the chosen iso e i.
    have hC : (∃ h : T.left ⟶ ((Subobject.underlying.obj (P i).val).X.left), h ≫ ((Subobject.arrow (P i).val).hom.hom.left ≫ eIso.hom) = f.left ≫ eIso.hom) ↔ ∃ h' : T.left ⟶ Spec (CommRingCat.of (Rcat ⧸ I i)), h' ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I i))) = f.left ≫ eIso.hom := by
      constructor
      · rintro ⟨h, hh⟩
        refine ⟨h ≫ (e i).hom, ?_⟩
        rw [Category.assoc, ← hI i]
        exact hh
      · rintro ⟨h', hh'⟩
        refine ⟨h' ≫ (e i).inv, ?_⟩
        have hInner : (e i).inv ≫ ((e i).hom ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I i)))) = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I i))) := by
          rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
        calc (h' ≫ (e i).inv) ≫ ((Subobject.arrow (P i).val).hom.hom.left ≫ eIso.hom)
            = h' ≫ ((e i).inv ≫ ((e i).hom ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I i))))) := by
              rw [Category.assoc, hI i]
          _ = h' ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I i))) := by
              rw [hInner]
          _ = f.left ≫ eIso.hom := hh'
    -- Step D: Spec.map factoring is ideal containment (core).
    have hD : (∃ h' : T.left ⟶ Spec (CommRingCat.of (Rcat ⧸ I i)), h' ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I i))) = f.left ≫ eIso.hom) ↔ I i ≤ RingHom.ker phi.hom := by
      -- Factorization through a closed immersion is kernel inequality.
      have hFac : (∃ h' : T.left ⟶ Spec (CommRingCat.of (Rcat ⧸ I i)), h' ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I i))) = f.left ≫ eIso.hom) ↔ (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I i)))).ker ≤ (f.left ≫ eIso.hom).ker := by
        constructor
        · rintro ⟨h', hh'⟩
          calc (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I i)))).ker
              ≤ (h' ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I i)))).ker := Scheme.Hom.le_ker_comp _ _
            _ = (f.left ≫ eIso.hom).ker := by rw [hh']
        · intro hle
          haveI : IsClosedImmersion (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I i)))) := IsClosedImmersion.spec_of_quotient_mk (I i)
          exact ⟨IsClosedImmersion.lift _ _ hle, IsClosedImmersion.lift_fac _ _ _⟩
      -- Affine kernels are ideal tops; compare at top.
      have hKerIff : (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I i)))).ker ≤ (f.left ≫ eIso.hom).ker ↔ RingHom.ker ((Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I i)))).appTop.hom) ≤ RingHom.ker ((f.left ≫ eIso.hom).appTop.hom) := by
        rw [Scheme.ker_of_isAffine, Scheme.ker_of_isAffine]
        constructor
        · intro hle
          have htop := hle (⟨(⊤ : (Spec Rcat).Opens), isAffineOpen_top (Spec Rcat)⟩ : (Spec Rcat).affineOpens)
          simpa using htop
        · intro hle
          apply Scheme.IdealSheafData.le_of_isAffine
          simpa using hle
      -- Transfer ideals from global sections to Rcat.
      have hIdeal : RingHom.ker ((Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I i)))).appTop.hom) ≤ RingHom.ker ((f.left ≫ eIso.hom).appTop.hom) ↔ I i ≤ RingHom.ker phi.hom := by
        -- Compute the kernel of the quotient Spec.map via GammaSpecIso naturality.
        have hJG : RingHom.ker ((Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I i)))).appTop.hom) = (I i).map (Scheme.ΓSpecIso Rcat).inv.hom := by
          calc RingHom.ker ((Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I i)))).appTop.hom)
              = RingHom.ker (((Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I i)))).appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of (Rcat ⧸ I i))).hom).hom) :=
                (RingHom.ker_comp_of_injective _ (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of (Rcat ⧸ I i))).hom).1).symm
            _ = (RingHom.ker (CommRingCat.ofHom (Ideal.Quotient.mk (I i))).hom).comap (Scheme.ΓSpecIso Rcat).hom.hom := by
                rw [Scheme.ΓSpecIso_naturality, CommRingCat.hom_comp, RingHom.comap_ker]
            _ = (RingHom.ker (CommRingCat.ofHom (Ideal.Quotient.mk (I i))).hom).map (Scheme.ΓSpecIso Rcat).inv.hom :=
                Ideal.comap_symm (Scheme.ΓSpecIso Rcat).symm.commRingCatIsoToRingEquiv
            _ = (I i).map (Scheme.ΓSpecIso Rcat).inv.hom := by
                simp
        rw [hJG]
        -- Kernel of phi is comap of kernel of appTop.
        have hKerPhi : RingHom.ker phi.hom = (RingHom.ker ((f.left ≫ eIso.hom).appTop.hom)).comap (Scheme.ΓSpecIso Rcat).inv.hom :=
          (RingHom.comap_ker _ _).symm
        rw [hKerPhi, Ideal.map_le_iff_le_comap]
      exact (hFac.trans hKerIff).trans hIdeal
    exact (hA.trans (hB.trans hC)).trans hD
  constructor
  · intro hall i _hi
    exact hall i
  · intro hs
    intro i
    have hS : ∀ j : J, j ∈ s → I j ≤ RingHom.ker phi.hom := by
      intro j hj
      exact (hPer j).mp (hs j hj)
    have hSup : (⨆ j ∈ s, I j) ≤ RingHom.ker phi.hom := by
      refine iSup_le fun j ↦ iSup_le fun hj ↦ hS j hj
    rw [hs_eq] at hSup
    have hIi : I i ≤ RingHom.ker phi.hom := le_trans (le_iSup I i) hSup
    exact (hPer i).mpr hIi
