module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Scheme.FunctionField
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.Topology.KrullDimension
import HodgeAtoms.Nodes.def.chow.generic_fibre_degree_zero
import Hironaka.Scheme.Smooth.LocalBlowUp
import Mathlib.RingTheory.HopkinsLevitzki
import Mathlib.Tactic.Algebraize

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- For a dominant morphism of integral schemes, finiteness of the scheme generic fibre
implies finiteness of the induced function-field extension. The generic stalk of
the source agrees with the stalk at its lift in the generic fibre. That stalk is
finite over the target function field since it is a localization of a finite
algebra over a field and such a localization is a quotient. -/
@[blueprint "finite_function_field_of_finite_generic_pullback"]
theorem finiteDimensional_functionField_of_isFinite_pullback_snd
    {X Y : Scheme.{u}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral Y]
    (f : X ⟶ Y) [IsDominant f]
    (hf : IsFinite (Limits.pullback.snd f (Y.fromSpecStalk (genericPoint Y)))) :
    letI : Algebra Y.functionField X.functionField :=
      (AlgebraicGeometry.Scheme.Hom.functionFieldMap f).hom.toAlgebra
    FiniteDimensional Y.functionField X.functionField := by
  classical
  letI : Algebra Y.functionField X.functionField :=
    (AlgebraicGeometry.Scheme.Hom.functionFieldMap f).hom.toAlgebra
  haveI : IsFinite (Limits.pullback.snd f (Y.fromSpecStalk (genericPoint Y))) := hf
  -- The point of the generic fibre over the generic point of `X`.
  set m := Limits.pullback.lift (X.fromSpecStalk (genericPoint X))
      (Spec.map (AlgebraicGeometry.Scheme.Hom.functionFieldMap f))
      (Scheme.Hom.SpecMap_functionFieldMap_fromSpecStalk f).symm with hm
  set pz := m (IsLocalRing.closedPoint _) with hpz
  have hfstpz : Limits.pullback.fst f (Y.fromSpecStalk (genericPoint Y)) pz =
      genericPoint X := by
    have h1 : (m ≫ Limits.pullback.fst f (Y.fromSpecStalk (genericPoint Y)))
        (IsLocalRing.closedPoint _) = genericPoint X := by
      rw [hm, Limits.pullback.lift_fst]
      exact Scheme.fromSpecStalk_closedPoint
    exact h1
  haveI : Flat (Y.fromSpecStalk (genericPoint Y)) := AlgebraicGeometry.flat_fromSpecStalk _
  haveI : Flat (Limits.pullback.fst f (Y.fromSpecStalk (genericPoint Y))) :=
    inferInstanceAs (Flat (Limits.pullback.fst f (Y.fromSpecStalk (genericPoint Y))))
  haveI : SurjectiveOnStalks (Limits.pullback.fst f (Y.fromSpecStalk (genericPoint Y))) := by
    infer_instance
  haveI : IsIso ((Limits.pullback.fst f (Y.fromSpecStalk (genericPoint Y))).stalkMap pz) :=
    HodgeAtoms.AlgebraicCycle.isIso_stalkMap_of_flat_of_surjectiveOnStalks _ pz
  -- Affine-local data at the top opens.
  set φ := Limits.pullback.snd f (Y.fromSpecStalk (genericPoint Y)) with hφ
  have haffP : IsAffine (Limits.pullback f (Y.fromSpecStalk (genericPoint Y))) :=
    isAffine_of_isAffineHom φ
  haveI : IsAffine (Limits.pullback f (Y.fromSpecStalk (genericPoint Y))) := haffP
  have hU : IsAffineOpen (⊤ : (Spec Y.functionField).Opens) := isAffineOpen_top _
  have hV : IsAffineOpen (φ ⁻¹ᵁ (⊤ : (Spec Y.functionField).Opens)) := hU.preimage φ
  letI := (φ.appLE ⊤ (φ ⁻¹ᵁ (⊤ : (Spec Y.functionField).Opens)) le_rfl).hom.toAlgebra
  letI := ((Scheme.ΓSpecIso Y.functionField).inv ≫
    φ.appLE ⊤ (φ ⁻¹ᵁ (⊤ : (Spec Y.functionField).Opens)) le_rfl).hom.toAlgebra
  set p := (hU.primeIdealOf ⟨φ pz, trivial⟩).asIdeal with hp
  have hpzmem : pz ∈ φ ⁻¹ᵁ (⊤ : (Spec Y.functionField).Opens) := by
    trivial
  set q := (hV.primeIdealOf ⟨pz, hpzmem⟩).asIdeal with hq
  have hqp : q.under Γ(Spec Y.functionField, ⊤) = p :=
    congrArg PrimeSpectrum.asIdeal
      (IsAffineOpen.comap_primeIdealOf_appLE ⊤ hU _ hV le_rfl hpzmem)
  haveI : q.LiesOver p := ⟨hqp.symm⟩
  haveI : p.IsPrime := by rw [hp]; infer_instance
  haveI : q.IsPrime := by rw [hq]; infer_instance
  letI : Algebra (Localization.AtPrime p) (Localization.AtPrime q) :=
    Localization.AtPrime.algebraOfLiesOver p q
  letI := ((algebraMap Γ(Limits.pullback f (Y.fromSpecStalk (genericPoint Y)),
      φ ⁻¹ᵁ (⊤ : (Spec Y.functionField).Opens)) (Localization.AtPrime q)).comp
    (algebraMap Y.functionField
      Γ(Limits.pullback f (Y.fromSpecStalk (genericPoint Y)),
        φ ⁻¹ᵁ (⊤ : (Spec Y.functionField).Opens)))).toAlgebra
  letI := ((algebraMap Γ(Spec Y.functionField, ⊤) (Localization.AtPrime p)).comp
    (Scheme.ΓSpecIso Y.functionField).inv.hom).toAlgebra
  have htower_eq : ∀ x : Y.functionField,
      algebraMap Y.functionField (Localization.AtPrime q) x =
        algebraMap (Localization.AtPrime p) (Localization.AtPrime q)
          (algebraMap Y.functionField (Localization.AtPrime p) x) := by
    intro x
    show algebraMap Γ(Limits.pullback f (Y.fromSpecStalk (genericPoint Y)),
        φ ⁻¹ᵁ (⊤ : (Spec Y.functionField).Opens)) (Localization.AtPrime q)
        ((φ.appLE ⊤ (φ ⁻¹ᵁ (⊤ : (Spec Y.functionField).Opens)) le_rfl).hom
          ((Scheme.ΓSpecIso Y.functionField).inv.hom x)) =
      algebraMap (Localization.AtPrime p) (Localization.AtPrime q)
        (algebraMap Γ(Spec Y.functionField, ⊤) (Localization.AtPrime p)
          ((Scheme.ΓSpecIso Y.functionField).inv.hom x))
    rw [Localization.AtPrime.algebraMap_eq]
    exact (Localization.localRingHom_to_map p q _ _ _).symm
  -- Finiteness of a bijective ring hom, used for isomorphisms below.
  have hfin_iso : ∀ {A B : CommRingCat} (g : A ⟶ B) [IsIso g], g.hom.Finite := by
    intro A B g _
    have hsurj : Function.Surjective g.hom :=
      ((ConcreteCategory.isIso_iff_bijective g).mp inferInstance).2
    algebraize [g.hom]
    exact (RingHom.finite_algebraMap).mpr
      (Module.Finite.of_surjective (Algebra.linearMap _ _) hsurj)
  have hfinΓ : Module.Finite Y.functionField
      Γ(Limits.pullback f (Y.fromSpecStalk (genericPoint Y)),
        φ ⁻¹ᵁ (⊤ : (Spec Y.functionField).Opens)) := by
    have h1 : (φ.appLE ⊤ (φ ⁻¹ᵁ (⊤ : (Spec Y.functionField).Opens)) le_rfl).hom.Finite := by
      rw [← φ.app_eq_appLE]
      exact φ.finite_app ⊤ hU
    have h2 := RingHom.Finite.comp h1 (hfin_iso ((Scheme.ΓSpecIso Y.functionField).inv))
    exact (RingHom.finite_algebraMap).mp h2
  have hart : IsArtinianRing
      Γ(Limits.pullback f (Y.fromSpecStalk (genericPoint Y)),
        φ ⁻¹ᵁ (⊤ : (Spec Y.functionField).Opens)) := by
    haveI : Module.Finite Y.functionField
        Γ(Limits.pullback f (Y.fromSpecStalk (genericPoint Y)),
          φ ⁻¹ᵁ (⊤ : (Spec Y.functionField).Opens)) := hfinΓ
    have hnoeth : IsNoetherianRing
        Γ(Limits.pullback f (Y.fromSpecStalk (genericPoint Y)),
          φ ⁻¹ᵁ (⊤ : (Spec Y.functionField).Opens)) :=
      Algebra.FiniteType.isNoetherianRing Y.functionField _
    have hdim : Ring.KrullDimLE 0
        Γ(Limits.pullback f (Y.fromSpecStalk (genericPoint Y)),
          φ ⁻¹ᵁ (⊤ : (Spec Y.functionField).Opens)) := by
      apply Ring.KrullDimLE.mk₀
      intro I hI
      haveI := hI
      have hfieldI : IsField
          (Γ(Limits.pullback f (Y.fromSpecStalk (genericPoint Y)),
            φ ⁻¹ᵁ (⊤ : (Spec Y.functionField).Opens)) ⧸ I) := by
        have : Algebra.IsIntegral Y.functionField
            (Γ(Limits.pullback f (Y.fromSpecStalk (genericPoint Y)),
              φ ⁻¹ᵁ (⊤ : (Spec Y.functionField).Opens)) ⧸ I) := by infer_instance
        exact isField_of_isIntegral_of_isField' (Field.toIsField Y.functionField)
      have hbot : (⊥ : Ideal
          (Γ(Limits.pullback f (Y.fromSpecStalk (genericPoint Y)),
            φ ⁻¹ᵁ (⊤ : (Spec Y.functionField).Opens)) ⧸ I)).IsMaximal := by
        letI := hfieldI.toField
        exact Ideal.bot_isMaximal
      exact (Ideal.bot_quotient_isMaximal_iff I).mp hbot
    exact IsNoetherianRing.isArtinianRing_of_krullDimLE_zero
  haveI := hart
  have hsurj : Function.Surjective
      (algebraMap Γ(Limits.pullback f (Y.fromSpecStalk (genericPoint Y)),
        φ ⁻¹ᵁ (⊤ : (Spec Y.functionField).Opens)) (Localization.AtPrime q)) :=
    IsArtinianRing.localization_surjective q.primeCompl _
  have hfinG : @Module.Finite
      Γ(Limits.pullback f (Y.fromSpecStalk (genericPoint Y)),
        φ ⁻¹ᵁ (⊤ : (Spec Y.functionField).Opens)) (Localization.AtPrime q) _ _
      Algebra.toModule :=
    Module.Finite.of_surjective (Algebra.linearMap _ _) hsurj
  have hfinLoc : Module.Finite (Localization.AtPrime p) (Localization.AtPrime q) := by
    obtain ⟨T, hT⟩ := hfinΓ
    use T.image (algebraMap Γ(Limits.pullback f (Y.fromSpecStalk (genericPoint Y)),
      φ ⁻¹ᵁ (⊤ : (Spec Y.functionField).Opens)) (Localization.AtPrime q))
    rw [eq_top_iff]
    intro z _
    obtain ⟨γ, rfl⟩ := hsurj z
    have hγ : γ ∈ Submodule.span Y.functionField
        (T : Set Γ(Limits.pullback f (Y.fromSpecStalk (genericPoint Y)),
          φ ⁻¹ᵁ (⊤ : (Spec Y.functionField).Opens))) := by
      rw [hT]
      trivial
    have key : ∀ γ ∈ Submodule.span Y.functionField
        (T : Set Γ(Limits.pullback f (Y.fromSpecStalk (genericPoint Y)),
          φ ⁻¹ᵁ (⊤ : (Spec Y.functionField).Opens))),
        algebraMap _ (Localization.AtPrime q) γ ∈
          Submodule.span (Localization.AtPrime p)
            ↑(T.image (algebraMap _ (Localization.AtPrime q))) := by
      intro γ hγ
      induction hγ using Submodule.span_induction with
      | mem γ hγT =>
          exact Submodule.subset_span
            (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨γ, hγT, rfl⟩))
      | zero =>
          rw [map_zero]
          exact Submodule.zero_mem _
      | add x y _ _ ihx ihy =>
          rw [map_add]
          exact Submodule.add_mem _ ihx ihy
      | smul r x _ ih =>
          simp only [Algebra.smul_def, map_mul]
          rw [show algebraMap Γ(Limits.pullback f (Y.fromSpecStalk (genericPoint Y)),
                φ ⁻¹ᵁ (⊤ : (Spec Y.functionField).Opens)) (Localization.AtPrime q)
              (algebraMap Y.functionField
                Γ(Limits.pullback f (Y.fromSpecStalk (genericPoint Y)),
                  φ ⁻¹ᵁ (⊤ : (Spec Y.functionField).Opens)) r) =
              algebraMap (Localization.AtPrime p) (Localization.AtPrime q)
                (algebraMap Y.functionField (Localization.AtPrime p) r) from htower_eq r]
          simp only [← Algebra.smul_def]
          exact Submodule.smul_mem _ _ ih
    exact key γ hγ
  -- The stalk map of the finite generic fibre is finite.
  have hφfin : (φ.stalkMap pz).hom.Finite := by
    rw [RingHom.finite_respectsIso.arrow_mk_iso_iff
      (IsAffineOpen.arrowStalkMapIso φ ⊤ hU _ hV le_rfl hpzmem)]
    exact (RingHom.finite_algebraMap).mpr hfinLoc
  -- The pullback square on stalks.
  have hpt' : f ((Limits.pullback.fst f (Y.fromSpecStalk (genericPoint Y))) pz) =
      (Y.fromSpecStalk (genericPoint Y)) (φ pz) := by
    show ((Limits.pullback.fst f (Y.fromSpecStalk (genericPoint Y))) ≫ f) pz =
      (φ ≫ Y.fromSpecStalk (genericPoint Y)) pz
    rw [Limits.pullback.condition]
  have hcond : (Y.fromSpecStalk (genericPoint Y)).stalkMap (φ pz) ≫ φ.stalkMap pz =
      ((Y.presheaf.stalkCongr (.of_eq hpt'.symm)).hom ≫
        f.stalkMap ((Limits.pullback.fst f (Y.fromSpecStalk (genericPoint Y))) pz)) ≫
        (Limits.pullback.fst f (Y.fromSpecStalk (genericPoint Y))).stalkMap pz := by
    have h := Scheme.Hom.stalkMap_congr (φ ≫ Y.fromSpecStalk (genericPoint Y))
      ((Limits.pullback.fst f (Y.fromSpecStalk (genericPoint Y))) ≫ f)
      (by rw [hφ]; exact (Limits.pullback.condition).symm) pz pz rfl
    rw [Scheme.Hom.stalkMap_comp, Scheme.Hom.stalkMap_comp] at h
    have hcP : ((Limits.pullback f (Y.fromSpecStalk (genericPoint Y))).presheaf.stalkCongr
        (.of_eq (rfl : pz = pz))).hom = 𝟙 _ := by
      simp
    rw [hcP] at h
    simp only [Category.comp_id] at h
    simp only [Category.assoc] at h ⊢
    exact h
  have hpt : f (genericPoint X) = (Y.fromSpecStalk (genericPoint Y)) (φ pz) := by
    rw [← hfstpz]
    exact hpt'
  have hA : f.stalkMap ((Limits.pullback.fst f (Y.fromSpecStalk (genericPoint Y))) pz) ≫
        (X.presheaf.stalkCongr (.of_eq hfstpz)).hom =
      (Y.presheaf.stalkCongr (.of_eq (congrArg f hfstpz))).hom ≫
        f.stalkMap (genericPoint X) :=
    Scheme.Hom.stalkMap_congr f f rfl _ _ hfstpz
  have stepB : f.stalkMap ((Limits.pullback.fst f (Y.fromSpecStalk (genericPoint Y))) pz) =
      (Y.presheaf.stalkCongr (.of_eq hpt'.symm)).inv ≫
        (Y.fromSpecStalk (genericPoint Y)).stalkMap (φ pz) ≫ φ.stalkMap pz ≫
        inv ((Limits.pullback.fst f (Y.fromSpecStalk (genericPoint Y))).stalkMap pz) := by
    calc f.stalkMap ((Limits.pullback.fst f (Y.fromSpecStalk (genericPoint Y))) pz)
        = (Y.presheaf.stalkCongr (.of_eq hpt'.symm)).inv ≫
            ((Y.presheaf.stalkCongr (.of_eq hpt'.symm)).hom ≫
              f.stalkMap ((Limits.pullback.fst f (Y.fromSpecStalk (genericPoint Y))) pz)) := by
          rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
      _ = (Y.presheaf.stalkCongr (.of_eq hpt'.symm)).inv ≫
            (((Y.presheaf.stalkCongr (.of_eq hpt'.symm)).hom ≫
              f.stalkMap ((Limits.pullback.fst f (Y.fromSpecStalk (genericPoint Y))) pz)) ≫
              (Limits.pullback.fst f (Y.fromSpecStalk (genericPoint Y))).stalkMap pz) ≫
              inv ((Limits.pullback.fst f (Y.fromSpecStalk (genericPoint Y))).stalkMap pz) := by
          simp only [Category.assoc, IsIso.hom_inv_id, Category.comp_id]
      _ = (Y.presheaf.stalkCongr (.of_eq hpt'.symm)).inv ≫
            (((Y.fromSpecStalk (genericPoint Y)).stalkMap (φ pz) ≫ φ.stalkMap pz) ≫
              inv ((Limits.pullback.fst f (Y.fromSpecStalk (genericPoint Y))).stalkMap pz)) := by
          rw [← hcond]
      _ = (Y.presheaf.stalkCongr (.of_eq hpt'.symm)).inv ≫
            (Y.fromSpecStalk (genericPoint Y)).stalkMap (φ pz) ≫ φ.stalkMap pz ≫
            inv ((Limits.pullback.fst f (Y.fromSpecStalk (genericPoint Y))).stalkMap pz) := by
          simp only [Category.assoc]
  have hfin_f : (f.stalkMap (genericPoint X)).hom.Finite := by
    have hf_eq : f.stalkMap (genericPoint X) =
        (Y.presheaf.stalkCongr (.of_eq (congrArg f hfstpz))).inv ≫
          (Y.presheaf.stalkCongr (.of_eq hpt'.symm)).inv ≫
          (Y.fromSpecStalk (genericPoint Y)).stalkMap (φ pz) ≫ φ.stalkMap pz ≫
          inv ((Limits.pullback.fst f (Y.fromSpecStalk (genericPoint Y))).stalkMap pz) ≫
          (X.presheaf.stalkCongr (.of_eq hfstpz)).hom := by
      calc f.stalkMap (genericPoint X)
          = (Y.presheaf.stalkCongr (.of_eq (congrArg f hfstpz))).inv ≫
              ((Y.presheaf.stalkCongr (.of_eq (congrArg f hfstpz))).hom ≫
                f.stalkMap (genericPoint X)) := by
            rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
        _ = (Y.presheaf.stalkCongr (.of_eq (congrArg f hfstpz))).inv ≫
              (f.stalkMap ((Limits.pullback.fst f (Y.fromSpecStalk (genericPoint Y))) pz) ≫
                (X.presheaf.stalkCongr (.of_eq hfstpz)).hom) := by
            rw [← hA]
        _ = (Y.presheaf.stalkCongr (.of_eq (congrArg f hfstpz))).inv ≫
              f.stalkMap ((Limits.pullback.fst f (Y.fromSpecStalk (genericPoint Y))) pz) ≫
              (X.presheaf.stalkCongr (.of_eq hfstpz)).hom := by
            simp only [Category.assoc]
        _ = (Y.presheaf.stalkCongr (.of_eq (congrArg f hfstpz))).inv ≫
              ((Y.presheaf.stalkCongr (.of_eq hpt'.symm)).inv ≫
                (Y.fromSpecStalk (genericPoint Y)).stalkMap (φ pz) ≫ φ.stalkMap pz ≫
                inv ((Limits.pullback.fst f (Y.fromSpecStalk (genericPoint Y))).stalkMap pz)) ≫
              (X.presheaf.stalkCongr (.of_eq hfstpz)).hom := by
            rw [stepB]
        _ = (Y.presheaf.stalkCongr (.of_eq (congrArg f hfstpz))).inv ≫
              (Y.presheaf.stalkCongr (.of_eq hpt'.symm)).inv ≫
              (Y.fromSpecStalk (genericPoint Y)).stalkMap (φ pz) ≫ φ.stalkMap pz ≫
              inv ((Limits.pullback.fst f (Y.fromSpecStalk (genericPoint Y))).stalkMap pz) ≫
              (X.presheaf.stalkCongr (.of_eq hfstpz)).hom := by
            simp only [Category.assoc]
    rw [hf_eq]
    simp only [CommRingCat.hom_comp]
    refine RingHom.Finite.comp ?_ (hfin_iso _)
    refine RingHom.Finite.comp ?_ (hfin_iso _)
    refine RingHom.Finite.comp ?_ (hfin_iso _)
    refine RingHom.Finite.comp ?_ hφfin
    exact RingHom.Finite.comp (hfin_iso _) (hfin_iso _)
  have hff : (AlgebraicGeometry.Scheme.Hom.functionFieldMap f).hom.Finite := by
    rw [← Scheme.Hom.stalkCongr_hom_stalkMap_genericPoint]
    simp only [CommRingCat.hom_comp]
    apply RingHom.Finite.comp
    · exact hfin_f
    · exact hfin_iso _
  exact (RingHom.finite_algebraMap).mp hff

end HodgeAtoms.Stack
