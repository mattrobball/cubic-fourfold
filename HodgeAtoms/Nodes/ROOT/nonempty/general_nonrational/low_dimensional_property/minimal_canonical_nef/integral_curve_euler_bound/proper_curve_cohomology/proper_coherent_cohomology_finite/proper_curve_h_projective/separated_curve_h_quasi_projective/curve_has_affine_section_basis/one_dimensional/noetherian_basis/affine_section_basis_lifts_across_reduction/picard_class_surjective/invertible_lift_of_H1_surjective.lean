module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Noetherian
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Basic
public import TauCeti.CategoryTheory.Sites.Units
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import TauCeti.Topology.Sheaves.Cohomology.Instances
import TauCeti.CategoryTheory.Sites.NonabelianCohomology.SheafH.Basic
import TauCeti.AlgebraicGeometry.LineBundle.Basic
import TauCeti.AlgebraicGeometry.LineBundle.LocalBasis
import TauCeti.AlgebraicGeometry.LineBundle.Pullback
import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

public section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace

universe u

namespace HodgeAtoms

@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.proper_coherent_cohomology_finite.proper_curve_h_projective.separated_curve_h_quasi_projective.curve_has_affine_section_basis.one_dimensional.noetherian_basis.affine_section_basis_lifts_across_reduction.picard_class_surjective.invertible_lift_of_H1_surjective"]
theorem invertible_lift_of_H1_surjective
    {X Z : Scheme.{u}} [IsNoetherian X] [IsNoetherian Z]
    (i : Z ⟶ X) [hi : IsClosedImmersion i]
    (hsurj_base : Function.Surjective i.base)
    (hsurj_H1 : Function.Surjective
      (CategoryTheory.Sheaf.H.map
        ((CategoryTheory.Sheaf.additiveUnitsFunctor (Opens.grothendieckTopology X.carrier)).map
          (⟨i.c⟩ : X.sheaf ⟶ (TopCat.Sheaf.pushforward CommRingCat.{u} i.base).obj Z.sheaf)) 1)) :
    ∀ (M : Z.Modules),
      TauCeti.SheafOfModules.IsInvertible (R := Z.ringCatSheaf) M →
      ∃ L : X.Modules,
        TauCeti.SheafOfModules.IsInvertible (R := X.ringCatSheaf) L ∧
        Nonempty ((Scheme.Modules.pullback i).obj L ≅ M) := by
  intro M hM
  have : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible Z M := hM
  let J := Opens.grothendieckTopology X.carrier
  let FX : Sheaf J AddCommGrpCat.{u} := (Sheaf.additiveUnitsFunctor J).obj X.sheaf
  let GX : Sheaf J GrpCat.{u} := (abelianSheafToGrpSheaf J).obj FX
  let eFX (U : X.Opens) : Additive (Γ(X, U)ˣ) ≃+ FX.obj.obj (op U) :=
    { toFun := id, invFun := id, left_inv := fun _ => rfl, right_inv := fun _ => rfl,
      map_add' := fun _ _ => rfl }
  let eX (U : X.Opens) : Γ(X, U)ˣ ≃* GX.obj.obj (op U) :=
    { toFun := fun g => abelianSheafToGrpSheafObjEquiv FX (op U) (.ofAdd (eFX U (.ofMul g)))
      invFun := fun g =>
        Additive.toMul ((eFX U).symm ((abelianSheafToGrpSheafObjEquiv FX (op U)).symm g).toAdd)
      left_inv := fun g => by
        dsimp only
        rw [MulEquiv.symm_apply_apply, toAdd_ofAdd, AddEquiv.symm_apply_apply, toMul_ofMul]
      right_inv := fun g => by
        dsimp only
        rw [ofMul_toMul, AddEquiv.apply_symm_apply, ofAdd_toAdd, MulEquiv.apply_symm_apply]
      map_mul' := fun a b => by
        rw [ofMul_mul, map_add, ofAdd_add, map_mul] }
  have heX_map : ∀ {U V : X.Opens} (f : V ⟶ U) (g : Γ(X, U)ˣ),
      GX.obj.map f.op (eX U g) = eX V (Units.map (X.presheaf.map f.op).hom.toMonoidHom g) := by
    intro U V f g
    exact (abelianSheafToGrpSheaf_map_abelianSheafToGrpSheafObjEquiv FX f.op
        (.ofAdd (eFX U (.ofMul g)))).trans
      (congrArg (fun x => abelianSheafToGrpSheafObjEquiv FX (op V) (.ofAdd x))
        (Sheaf.additiveUnitsFunctor_obj_map_apply J X.sheaf f.op (.ofMul g)))
  -- Single cached synthesis of sheaf gluing (and uniqueness derived from it).
  have hAb_glue : ∀ {Y : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} Y) (_ : F.IsSheaf)
      {ι : Type u} (U : ι → Opens Y) (V : Opens Y) (iUV : ∀ k, U k ⟶ V) (_ : V ≤ iSup U)
      (sf : ∀ k, F.obj (op (U k))) (_ : TopCat.Presheaf.IsCompatible F U sf),
      ∃! s : F.obj (op V), ∀ k, F.map (iUV k).op s = sf k := by
    intro Y F hF ι U V iUV hcov sf hcompat
    exact TopCat.Sheaf.existsUnique_gluing' (⟨F, hF⟩ : TopCat.Sheaf AddCommGrpCat.{u} Y) U V iUV hcov sf hcompat
  have hAb_eq : ∀ {Y : TopCat.{u}} (F : TopCat.Presheaf AddCommGrpCat.{u} Y) (_ : F.IsSheaf)
      {ι : Type u} (U : ι → Opens Y) (V : Opens Y) (iUV : ∀ k, U k ⟶ V) (_ : V ≤ iSup U)
      (s t : F.obj (op V)), (∀ k, F.map (iUV k).op s = F.map (iUV k).op t) → s = t := by
    intro Y F hF ι U V iUV hcov s t h
    have hcompat : TopCat.Presheaf.IsCompatible F U (fun k => F.map (iUV k).op s) := fun k l => by
      rw [← ConcreteCategory.comp_apply, ← F.map_comp, ← ConcreteCategory.comp_apply, ← F.map_comp]; rfl
    obtain ⟨_, -, hg⟩ := hAb_glue F hF U V iUV hcov _ hcompat
    exact (hg s fun _ => rfl).trans (hg t fun k => (h k).symm).symm
  have hRing_glue : ∀ {Y : TopCat.{u}} (F : TopCat.Sheaf CommRingCat.{u} Y)
      {ι : Type u} (U : ι → Opens Y) (V : Opens Y) (iUV : ∀ k, U k ⟶ V) (_ : V ≤ iSup U)
      (sf : ∀ k, F.obj.obj (op (U k))) (_ : TopCat.Presheaf.IsCompatible F.obj U sf),
      ∃! s : F.obj.obj (op V), ∀ k, F.obj.map (iUV k).op s = sf k := by
    intro Y F ι U V iUV hcov sf hcompat
    exact F.existsUnique_gluing' U V iUV hcov sf hcompat
  have hRing_eq : ∀ {Y : TopCat.{u}} (F : TopCat.Sheaf CommRingCat.{u} Y)
      {ι : Type u} (U : ι → Opens Y) (V : Opens Y) (iUV : ∀ k, U k ⟶ V) (_ : V ≤ iSup U)
      (s t : F.obj.obj (op V)), (∀ k, F.obj.map (iUV k).op s = F.obj.map (iUV k).op t) → s = t := by
    intro Y F ι U V iUV hcov s t h
    have hcompat : TopCat.Presheaf.IsCompatible F.obj U (fun k => F.obj.map (iUV k).op s) := fun k l => by
      rw [← ConcreteCategory.comp_apply, ← F.obj.map_comp, ← ConcreteCategory.comp_apply, ← F.obj.map_comp]; rfl
    obtain ⟨_, -, hg⟩ := hRing_glue F U V iUV hcov _ hcompat
    exact (hg s fun _ => rfl).trans (hg t fun k => (h k).symm).symm
  -- Steps 1 & 2 (behind an opacity barrier): build the frame torsor `PM` of `M` on `X`,
  -- lift it along `H¹(X, O_X^*) → H¹(X, i_* O_Z^*)` to a `GX`-torsor `Q`, and record
  -- the equivariant map `sM : Q(U) → Γ(M, i⁻¹ U)` into basis sections of `M`.
  have hlift : ∃ (Q : Sheaf.Torsor GX)
      (sM : ∀ (U : X.Opens), Q.sheaf.obj.obj (op U) → Γ(M, i ⁻¹ᵁ U)),
      (∀ (U : X.Opens) (q : Q.sheaf.obj.obj (op U)) (V : Z.Opens) (hVU : V ≤ i ⁻¹ᵁ U),
        Function.Bijective (fun r : Γ(Z, V) => r • M.presheaf.map (homOfLE hVU).op (sM U q))) ∧
      (∀ {U V : X.Opens} (f : V ⟶ U) (q : Q.sheaf.obj.obj (op U)),
        M.presheaf.map ((Opens.map i.base).map f).op (sM U q) =
          sM V (Q.sheaf.obj.map f.op q)) ∧
      (∀ (U : X.Opens) (g : Γ(X, U)ˣ) (q : Q.sheaf.obj.obj (op U)),
        sM U (eX U g • q) = i.app U (g : Γ(X, U)) • sM U q) := by
    let fRing : X.sheaf ⟶ (TopCat.Sheaf.pushforward CommRingCat.{u} i.base).obj Z.sheaf := ⟨i.c⟩
    let FZ : Sheaf J AddCommGrpCat.{u} :=
      (Sheaf.additiveUnitsFunctor J).obj ((TopCat.Sheaf.pushforward CommRingCat.{u} i.base).obj Z.sheaf)
    let φ : FX ⟶ FZ := (Sheaf.additiveUnitsFunctor J).map fRing
    let GZ : Sheaf J GrpCat.{u} := (abelianSheafToGrpSheaf J).obj FZ
    let ψ : GX ⟶ GZ := (abelianSheafToGrpSheaf J).map φ
    let eFZ (U : X.Opens) : Additive (Γ(Z, i ⁻¹ᵁ U)ˣ) ≃+ FZ.obj.obj (op U) :=
      { toFun := id, invFun := id, left_inv := fun _ => rfl, right_inv := fun _ => rfl,
        map_add' := fun _ _ => rfl }
    let eZ (U : X.Opens) : Γ(Z, i ⁻¹ᵁ U)ˣ ≃* GZ.obj.obj (op U) :=
      { toFun := fun g => abelianSheafToGrpSheafObjEquiv FZ (op U) (.ofAdd (eFZ U (.ofMul g)))
        invFun := fun g =>
          Additive.toMul ((eFZ U).symm ((abelianSheafToGrpSheafObjEquiv FZ (op U)).symm g).toAdd)
        left_inv := fun g => by
          dsimp only
          rw [MulEquiv.symm_apply_apply, toAdd_ofAdd, AddEquiv.symm_apply_apply, toMul_ofMul]
        right_inv := fun g => by
          dsimp only
          rw [ofMul_toMul, AddEquiv.apply_symm_apply, ofAdd_toAdd, MulEquiv.apply_symm_apply]
        map_mul' := fun a b => by
          rw [ofMul_mul, map_add, ofAdd_add, map_mul] }
    have heZ_map : ∀ {U V : X.Opens} (f : V ⟶ U) (g : Γ(Z, i ⁻¹ᵁ U)ˣ),
        GZ.obj.map f.op (eZ U g) =
          eZ V (Units.map (Z.presheaf.map ((Opens.map i.base).map f).op).hom.toMonoidHom g) := by
      intro U V f g
      exact (abelianSheafToGrpSheaf_map_abelianSheafToGrpSheafObjEquiv FZ f.op
          (.ofAdd (eFZ U (.ofMul g)))).trans
        (congrArg (fun x => abelianSheafToGrpSheafObjEquiv FZ (op V) (.ofAdd x))
          (Sheaf.additiveUnitsFunctor_obj_map_apply J
            ((TopCat.Sheaf.pushforward CommRingCat.{u} i.base).obj Z.sheaf) f.op (.ofMul g)))
    have hψ_app : ∀ (U : X.Opens) (g : Γ(X, U)ˣ),
        ψ.hom.app (op U) (eX U g) = eZ U (Units.map (i.app U).hom.toMonoidHom g) := by
      intro U g
      exact (abelianSheafToGrpSheaf_map_hom_app_abelianSheafToGrpSheafObjEquiv φ (op U)
          (.ofAdd (eFX U (.ofMul g)))).trans
        (congrArg (fun x => abelianSheafToGrpSheafObjEquiv FZ (op U) (.ofAdd x))
          (Sheaf.additiveUnitsFunctor_map_app_apply J fRing (op U) (.ofMul g)))
    let IsBasis (U : X.Opens) (m : Γ(M, i ⁻¹ᵁ U)) : Prop :=
      ∀ (V : Z.Opens) (hVU : V ≤ i ⁻¹ᵁ U),
        Function.Bijective (fun r : Γ(Z, V) => r • M.presheaf.map (homOfLE hVU).op m)
    have hIsBasis_res : ∀ {U V : X.Opens} (f : V ⟶ U) {m : Γ(M, i ⁻¹ᵁ U)},
        IsBasis U m → IsBasis V (M.presheaf.map ((Opens.map i.base).map f).op m) := by
      intro U V f m hm W hWV
      have hWU : W ≤ i ⁻¹ᵁ U := hWV.trans (Set.preimage_mono f.le)
      have hEq : M.presheaf.map (homOfLE hWV).op
          (M.presheaf.map ((Opens.map i.base).map f).op m) =
          M.presheaf.map (homOfLE hWU).op m := by
        rw [← ConcreteCategory.comp_apply, ← M.presheaf.map_comp]; rfl
      simpa only [hEq] using hm W hWU
    let PM_pre : TopCat.Presheaf (Type u) X.carrier :=
      { obj := fun U => { m : Γ(M, i ⁻¹ᵁ U.unop) // IsBasis U.unop m }
        map := fun {U V} f => TypeCat.ofHom fun m =>
          ⟨M.presheaf.map ((Opens.map i.base).map f.unop).op m.1, hIsBasis_res f.unop m.2⟩
        map_id := fun U => by
          ext m
          change M.presheaf.map (𝟙 _) m.1 = m.1
          rw [M.presheaf.map_id, ConcreteCategory.id_apply]
        map_comp := fun {U V W} f g => by
          ext m
          change M.presheaf.map _ m.1 = M.presheaf.map _ (M.presheaf.map _ m.1)
          rw [← ConcreteCategory.comp_apply, ← M.presheaf.map_comp]; rfl }
    have hPM_sheaf : Presheaf.IsSheaf J PM_pre := by
      apply TopCat.Presheaf.isSheaf_of_isSheafUniqueGluing_types
      intro ι U sf hcompat
      let W : X.Opens := iSup U
      let V : ι → Z.Opens := fun k => i ⁻¹ᵁ U k
      have hV_cov : i ⁻¹ᵁ W ≤ iSup V := fun z hz => by
        rw [Opens.mem_iSup]; obtain ⟨k, hk⟩ := Opens.mem_iSup.mp hz; exact ⟨k, hk⟩
      have hcompat' : TopCat.Presheaf.IsCompatible M.presheaf V (fun k => (sf k).1) :=
        fun k l => congrArg Subtype.val (hcompat k l)
      obtain ⟨m, hm_glue, hm_uniq⟩ := hAb_glue M.presheaf M.isSheaf V (i ⁻¹ᵁ W)
        (fun k => (Opens.map i.base).map (Opens.leISup U k)) hV_cov (fun k => (sf k).1) hcompat'
      have hm_basis : IsBasis W m := by
        intro O hOW
        let Ok : ι → Z.Opens := fun k => O ⊓ V k
        have hO_cov : O ≤ iSup Ok := fun z hz => by
          rw [Opens.mem_iSup]; obtain ⟨k, hk⟩ := Opens.mem_iSup.mp (hV_cov (hOW hz)); exact ⟨k, hz, hk⟩
        have hres_m : ∀ (k : ι) (O' : Z.Opens) (h1 : O' ≤ O) (h2 : O' ≤ V k),
            M.presheaf.map (homOfLE h1).op (M.presheaf.map (homOfLE hOW).op m) =
              M.presheaf.map (homOfLE h2).op (sf k).1 := by
          intro k O' h1 h2
          rw [← hm_glue k, ← ConcreteCategory.comp_apply, ← M.presheaf.map_comp,
            ← ConcreteCategory.comp_apply, ← M.presheaf.map_comp]; rfl
        constructor
        · intro r₁ r₂ hr
          apply hRing_eq Z.sheaf Ok O (fun k => homOfLE inf_le_left) hO_cov r₁ r₂
          intro k
          have h := congrArg (M.presheaf.map (homOfLE (inf_le_left : Ok k ≤ O)).op) hr
          rw [Scheme.Modules.map_smul, Scheme.Modules.map_smul,
            hres_m k (Ok k) inf_le_left inf_le_right] at h
          exact ((sf k).2 (Ok k) inf_le_right).1 h
        · intro s
          have hloc : ∀ k : ι, ∃ r : Γ(Z, Ok k),
              r • M.presheaf.map (homOfLE (inf_le_right : Ok k ≤ V k)).op (sf k).1 =
                M.presheaf.map (homOfLE (inf_le_left : Ok k ≤ O)).op s :=
            fun k => ((sf k).2 (Ok k) inf_le_right).2 _
          let rk : ∀ k : ι, Γ(Z, Ok k) := fun k => (hloc k).choose
          have hrk : ∀ k : ι,
              rk k • M.presheaf.map (homOfLE (inf_le_right : Ok k ≤ V k)).op (sf k).1 =
                M.presheaf.map (homOfLE (inf_le_left : Ok k ≤ O)).op s :=
            fun k => (hloc k).choose_spec
          have hrk_compat : TopCat.Presheaf.IsCompatible Z.presheaf Ok rk := by
            intro k l
            have hkl : Ok k ⊓ Ok l ≤ V k := inf_le_left.trans inf_le_right
            apply ((sf k).2 (Ok k ⊓ Ok l) hkl).1
            have h1 := congrArg (M.presheaf.map (Opens.infLELeft (Ok k) (Ok l)).op) (hrk k)
            have h2 := congrArg (M.presheaf.map (Opens.infLERight (Ok k) (Ok l)).op) (hrk l)
            rw [Scheme.Modules.map_smul] at h1 h2
            have hsf_eq : M.presheaf.map (Opens.infLERight (Ok k) (Ok l)).op
                (M.presheaf.map (homOfLE (inf_le_right : Ok l ≤ V l)).op (sf l).1) =
                M.presheaf.map (homOfLE hkl).op (sf k).1 := by
              rw [← ConcreteCategory.comp_apply, ← M.presheaf.map_comp]
              change M.presheaf.map (homOfLE (inf_le_right.trans inf_le_right : Ok k ⊓ Ok l ≤ V l)).op
                  (sf l).1 = _
              rw [← hres_m l (Ok k ⊓ Ok l) (inf_le_right.trans inf_le_left)
                    (inf_le_right.trans inf_le_right),
                  ← hres_m k (Ok k ⊓ Ok l) (inf_le_left.trans inf_le_left) hkl]
            have hsf_eq' : M.presheaf.map (Opens.infLELeft (Ok k) (Ok l)).op
                (M.presheaf.map (homOfLE (inf_le_right : Ok k ≤ V k)).op (sf k).1) =
                M.presheaf.map (homOfLE hkl).op (sf k).1 := by
              rw [← ConcreteCategory.comp_apply, ← M.presheaf.map_comp]; rfl
            have hs_eq : M.presheaf.map (Opens.infLELeft (Ok k) (Ok l)).op
                (M.presheaf.map (homOfLE (inf_le_left : Ok k ≤ O)).op s) =
                M.presheaf.map (Opens.infLERight (Ok k) (Ok l)).op
                  (M.presheaf.map (homOfLE (inf_le_left : Ok l ≤ O)).op s) := by
              rw [← ConcreteCategory.comp_apply, ← M.presheaf.map_comp,
                ← ConcreteCategory.comp_apply, ← M.presheaf.map_comp]; rfl
            rw [hsf_eq'] at h1; rw [hsf_eq] at h2
            exact h1.trans (hs_eq.trans h2.symm)
          obtain ⟨r, hr_glue, -⟩ := hRing_glue Z.sheaf Ok O
            (fun k => homOfLE inf_le_left) hO_cov rk hrk_compat
          have hr_glue' : ∀ k : ι,
              Z.presheaf.map (homOfLE (inf_le_left : Ok k ≤ O)).op r = rk k := hr_glue
          refine ⟨r, ?_⟩
          apply hAb_eq M.presheaf M.isSheaf Ok O (fun k => homOfLE inf_le_left) hO_cov
          intro k
          rw [Scheme.Modules.map_smul, hr_glue' k, hres_m k (Ok k) inf_le_left inf_le_right]
          exact hrk k
      refine ⟨⟨m, hm_basis⟩, fun k => Subtype.ext (hm_glue k), fun m' hm' => ?_⟩
      exact Subtype.ext (hm_uniq m'.1 fun k => congrArg Subtype.val (hm' k))
    let PM : Sheaf.Torsor GZ :=
      { sheaf := ⟨PM_pre, hPM_sheaf⟩
        mulAction := fun U =>
          { smul := fun g m => ⟨((eZ U.unop).symm g : Γ(Z, i ⁻¹ᵁ U.unop)) • m.1, by
              intro V hVU
              let g0 : Γ(Z, i ⁻¹ᵁ U.unop)ˣ := (eZ U.unop).symm g
              let gV : Γ(Z, V)ˣ := Units.map (Z.presheaf.map (homOfLE hVU).op).hom.toMonoidHom g0
              have hsmul_eq : ∀ r : Γ(Z, V),
                  r • M.presheaf.map (homOfLE hVU).op ((g0 : Γ(Z, i ⁻¹ᵁ U.unop)) • m.1) =
                    (r * (gV : Γ(Z, V))) • M.presheaf.map (homOfLE hVU).op m.1 := by
                intro r; rw [Scheme.Modules.map_smul, smul_smul]; rfl
              constructor
              · intro r₁ r₂ hr
                dsimp only at hr
                rw [hsmul_eq, hsmul_eq] at hr
                have h' := congrArg (· * (↑(gV⁻¹) : Γ(Z, V))) ((m.2 V hVU).1 hr)
                rw [mul_assoc, Units.mul_inv, mul_one, mul_assoc, Units.mul_inv, mul_one] at h'
                exact h'
              · intro s
                obtain ⟨r, hr⟩ := (m.2 V hVU).2 s
                refine ⟨r * (↑(gV⁻¹) : Γ(Z, V)), ?_⟩
                dsimp only; rw [hsmul_eq, mul_assoc, Units.inv_mul, mul_one]; exact hr⟩
            one_smul := fun m => Subtype.ext (by
              change ((eZ U.unop).symm 1 : Γ(Z, i ⁻¹ᵁ U.unop)) • m.1 = m.1
              rw [map_one, Units.val_one, one_smul])
            mul_smul := fun g₁ g₂ m => Subtype.ext (by
              change ((eZ U.unop).symm (g₁ * g₂) : Γ(Z, i ⁻¹ᵁ U.unop)) • m.1 =
                ((eZ U.unop).symm g₁ : Γ(Z, i ⁻¹ᵁ U.unop)) •
                  (((eZ U.unop).symm g₂ : Γ(Z, i ⁻¹ᵁ U.unop)) • m.1)
              rw [map_mul, Units.val_mul, mul_smul]) }
        map_smul := fun {U V} f g m => by
          rcases U with ⟨U⟩; rcases V with ⟨V⟩; rcases f with ⟨f⟩
          apply Subtype.ext
          change M.presheaf.map ((Opens.map i.base).map f).op
              (((eZ U).symm g : Γ(Z, i ⁻¹ᵁ U)) • m.1) =
            ((eZ V).symm (GZ.obj.map f.op g) : Γ(Z, i ⁻¹ᵁ V)) •
              M.presheaf.map ((Opens.map i.base).map f).op m.1
          rw [Scheme.Modules.map_smul]
          congr 1
        coversTop := by
          rw [Opens.coversTop_iff (X : Type u)]
          refine TopologicalSpace.IsOpenCover.mk (top_unique fun x _ => ?_)
          rw [Opens.mem_iSup]
          obtain ⟨z, rfl⟩ := hsurj_base x
          obtain ⟨W, t, hzW⟩ := Scheme.Modules.exists_mem_trivialization M z
          have hclosed_emb : Topology.IsClosedEmbedding i.base := hi.isClosedEmbedding
          have hopen_img : IsOpen (i.base '' (W : Set Z)) := by
            rw [← isClosed_compl_iff]
            have hcompl : (i.base '' (W : Set Z))ᶜ = i.base '' (W : Set Z)ᶜ := by
              ext y; obtain ⟨z', rfl⟩ := hsurj_base y
              simp only [Set.mem_compl_iff, Set.mem_image, hclosed_emb.injective.eq_iff,
                exists_eq_right]
            rw [hcompl]
            exact hclosed_emb.isClosedMap _ W.isOpen.isClosed_compl
          let U : X.Opens := ⟨i.base '' (W : Set Z), hopen_img⟩
          have hUW : i ⁻¹ᵁ U = W := Opens.ext (Set.preimage_image_eq (W : Set Z) hclosed_emb.injective)
          let m : Γ(M, i ⁻¹ᵁ U) := M.presheaf.map (eqToHom hUW).op
            (Scheme.Modules.trivializationGenerator M t)
          have hm : IsBasis U m := by
            intro O hOU
            have hOW : O ≤ W := hOU.trans hUW.le
            have hmap_eq : M.presheaf.map (homOfLE hOU).op m =
                M.presheaf.map (homOfLE hOW).op (Scheme.Modules.trivializationGenerator M t) := by
              dsimp only [m]; rw [← ConcreteCategory.comp_apply, ← M.presheaf.map_comp]; rfl
            constructor
            · intro r₁ r₂ hr
              dsimp only at hr; rw [hmap_eq] at hr
              obtain ⟨_, _, huniq⟩ := Scheme.Modules.existsUnique_eq_smul_map_trivializationGenerator
                M t (homOfLE hOW) (r₂ • M.presheaf.map (homOfLE hOW).op
                  (Scheme.Modules.trivializationGenerator M t))
              exact (huniq r₁ hr.symm).trans (huniq r₂ rfl).symm
            · intro s
              obtain ⟨r, hr, -⟩ := Scheme.Modules.existsUnique_eq_smul_map_trivializationGenerator
                M t (homOfLE hOW) s
              exact ⟨r, by rw [hmap_eq]; exact hr.symm⟩
          exact ⟨⟨U, ⟨⟨m, hm⟩⟩⟩, ⟨z, hzW, rfl⟩⟩
        bijective := fun U => by
          have hid : ∀ m : Γ(M, i ⁻¹ᵁ U.unop),
              M.presheaf.map (homOfLE (le_refl (i ⁻¹ᵁ U.unop))).op m = m := fun m => by
            have : homOfLE (le_refl (i ⁻¹ᵁ U.unop)) = 𝟙 _ := rfl
            rw [this, op_id, M.presheaf.map_id, ConcreteCategory.id_apply]
          constructor
          · rintro ⟨g₁, m₁⟩ ⟨g₂, m₂⟩ h
            obtain ⟨h1, rfl⟩ := Prod.ext_iff.mp h
            have h1'' : ((eZ U.unop).symm g₁ : Γ(Z, i ⁻¹ᵁ U.unop)) •
                  M.presheaf.map (homOfLE le_rfl).op m₁.1 =
                ((eZ U.unop).symm g₂ : Γ(Z, i ⁻¹ᵁ U.unop)) •
                  M.presheaf.map (homOfLE le_rfl).op m₁.1 := by
              rw [hid]; exact congrArg Subtype.val h1
            exact Prod.ext ((eZ U.unop).symm.injective
              (Units.ext ((m₁.2 (i ⁻¹ᵁ U.unop) le_rfl).1 h1''))) rfl
          · rintro ⟨m₂, m₁⟩
            obtain ⟨r, hr⟩ := (m₁.2 (i ⁻¹ᵁ U.unop) le_rfl).2 m₂.1
            obtain ⟨s, hs⟩ := (m₂.2 (i ⁻¹ᵁ U.unop) le_rfl).2 m₁.1
            rw [hid] at hr hs
            have hrs : r * s = 1 := by
              apply (m₂.2 (i ⁻¹ᵁ U.unop) le_rfl).1
              dsimp only at hr hs ⊢
              rw [hid, mul_smul, hs, hr, one_smul]
            let g0 : Γ(Z, i ⁻¹ᵁ U.unop)ˣ := Units.mkOfMulEqOne r s hrs
            refine ⟨(eZ U.unop g0, m₁), Prod.ext (Subtype.ext ?_) rfl⟩
            change ((eZ U.unop).symm (eZ U.unop g0) : Γ(Z, i ⁻¹ᵁ U.unop)) • m₁.1 = m₂.1
            rw [MulEquiv.symm_apply_apply]; exact hr }
    have hsurj_nonab : Function.Surjective (Sheaf.NonabelianH1.map ψ) := by
      intro y
      obtain ⟨x, hx⟩ := hsurj_H1 (Sheaf.NonabelianH1.equivSheafH FZ y)
      refine ⟨(Sheaf.NonabelianH1.equivSheafH FX).symm x, ?_⟩
      apply (Sheaf.NonabelianH1.equivSheafH FZ).injective
      rw [Sheaf.NonabelianH1.equivSheafH_map, Equiv.apply_symm_apply, hx]
    obtain ⟨qClass, hqClass⟩ := hsurj_nonab (Sheaf.NonabelianH1.mk PM)
    obtain ⟨Q, rfl⟩ := Sheaf.NonabelianH1.mk_surjective qClass
    obtain ⟨u, hu⟩ := (Sheaf.NonabelianH1.map_mk_eq_mk_iff (φ := ψ) (P := Q) (R := PM)).mp hqClass
    refine ⟨Q, fun U q => (u.hom.app (op U) q).1, fun U q => (u.hom.app (op U) q).2,
      fun {U V} f q => ?_, fun U g q => ?_⟩
    · have h := NatTrans.naturality_apply u.hom f.op q
      exact congrArg Subtype.val h.symm
    · have h := congrArg Subtype.val (hu (op U) (eX U g) q)
      rw [hψ_app] at h
      exact h.trans (by
        change ((eZ U).symm (eZ U (Units.map (i.app U).hom.toMonoidHom g)) : Γ(Z, i ⁻¹ᵁ U)) •
            (u.hom.app (op U) q).1 = _
        rw [MulEquiv.symm_apply_apply]; rfl)
  obtain ⟨Q, sM, hsM_basis, hsM_nat, hsM_smul⟩ := hlift
  -- Unique unit difference between two sections of `Q` over the same open.
  have hex_diff : ∀ {V : X.Opens} (q₁ q₂ : Q.sheaf.obj.obj (op V)),
      ∃ g : Γ(X, V)ˣ, eX V g • q₁ = q₂ := by
    intro V q₁ q₂
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq (GX.obj.obj (op V)) q₁ q₂
    exact ⟨(eX V).symm g, by simpa only [MulEquiv.apply_symm_apply] using hg⟩
  let unitDiff : ∀ {V : X.Opens} (q₁ q₂ : Q.sheaf.obj.obj (op V)), Γ(X, V)ˣ :=
    fun q₁ q₂ => (hex_diff q₁ q₂).choose
  have unitDiff_smul : ∀ {V : X.Opens} (q₁ q₂ : Q.sheaf.obj.obj (op V)),
      eX V (unitDiff q₁ q₂) • q₁ = q₂ :=
    fun q₁ q₂ => (hex_diff q₁ q₂).choose_spec
  have unitDiff_unique : ∀ {V : X.Opens} (q₁ q₂ : Q.sheaf.obj.obj (op V)) (g : Γ(X, V)ˣ),
      eX V g • q₁ = q₂ → g = unitDiff q₁ q₂ := fun q₁ q₂ g hg =>
    (eX _).injective (Q.smul_left_injective q₁ (hg.trans (unitDiff_smul q₁ q₂).symm))
  have unitDiff_self : ∀ {V : X.Opens} (q : Q.sheaf.obj.obj (op V)), unitDiff q q = 1 := fun q =>
    (unitDiff_unique q q 1 (by rw [map_one, one_smul])).symm
  have unitDiff_mul : ∀ {V : X.Opens} (q₁ q₂ : Q.sheaf.obj.obj (op V)) (g : Γ(X, V)ˣ),
      unitDiff q₁ (eX V g • q₂) = g * unitDiff q₁ q₂ := fun q₁ q₂ g =>
    (unitDiff_unique q₁ (eX _ g • q₂) (g * unitDiff q₁ q₂)
      (by rw [map_mul, mul_smul, unitDiff_smul])).symm
  have unitDiff_map : ∀ {U V : X.Opens} (h : V ≤ U) (q₁ q₂ : Q.sheaf.obj.obj (op U)),
      unitDiff (Q.sheaf.obj.map (homOfLE h).op q₁) (Q.sheaf.obj.map (homOfLE h).op q₂) =
        Units.map (X.presheaf.map (homOfLE h).op).hom.toMonoidHom (unitDiff q₁ q₂) := fun h q₁ q₂ =>
    (unitDiff_unique _ _ _ (by rw [← heX_map (homOfLE h), ← Q.map_smul, unitDiff_smul])).symm
  let ιQ := { U : X.Opens // Nonempty (Q.sheaf.obj.obj (op U)) }
  have hQ_cover : IsOpenCover (fun k : ιQ => k.1) :=
    (Opens.coversTop_iff (X : Type u) (fun k : ιQ => k.1)).mp Q.coversTop
  -- Steps 3 & 4 (behind a second opacity barrier): construct the associated invertible `O_X`-module `L`
  -- with its local basis sections `s₀` and evaluation maps `eval`.
  have hL_data : ∃ (L : X.Modules)
      (s₀ : ∀ (U : X.Opens), Q.sheaf.obj.obj (op U) → Γ(L, U))
      (eval : ∀ (U : X.Opens), Q.sheaf.obj.obj (op U) → Γ(L, U) → Γ(X, U)),
      TauCeti.SheafOfModules.IsInvertible (R := X.ringCatSheaf) L ∧
      (∀ (U : X.Opens) (q : Q.sheaf.obj.obj (op U)), eval U q (s₀ U q) = 1) ∧
      (∀ (U : X.Opens) (q : Q.sheaf.obj.obj (op U)) (α β : Γ(L, U)),
        eval U q (α + β) = eval U q α + eval U q β) ∧
      (∀ (U : X.Opens) (q : Q.sheaf.obj.obj (op U)) (r : Γ(X, U)) (α : Γ(L, U)),
        eval U q (r • α) = r * eval U q α) ∧
      (∀ {U V : X.Opens} (f : V ⟶ U) (q : Q.sheaf.obj.obj (op U)) (α : Γ(L, U)),
        eval V (Q.sheaf.obj.map f.op q) (L.presheaf.map f.op α) =
          X.presheaf.map f.op (eval U q α)) ∧
      (∀ (U : X.Opens) (g : Γ(X, U)ˣ) (q : Q.sheaf.obj.obj (op U)) (α : Γ(L, U)),
        eval U (eX U g • q) α = (↑(g⁻¹) : Γ(X, U)) * eval U q α) := by
    let L_obj (U : X.Opens) : Type u :=
      { α : ∀ (V : X.Opens), V ≤ U → Q.sheaf.obj.obj (op V) → Γ(X, V) //
        (∀ (V W : X.Opens) (hV : V ≤ U) (hWV : W ≤ V) (q : Q.sheaf.obj.obj (op V)),
          α W (hWV.trans hV) (Q.sheaf.obj.map (homOfLE hWV).op q) =
            X.presheaf.map (homOfLE hWV).op (α V hV q)) ∧
        (∀ (V : X.Opens) (hV : V ≤ U) (g : Γ(X, V)ˣ) (q : Q.sheaf.obj.obj (op V)),
          α V hV (eX V g • q) = (↑(g⁻¹) : Γ(X, V)) * α V hV q) }
    let L_add (U : X.Opens) : AddCommGroup (L_obj U) :=
      { add := fun α β => ⟨fun V hV q => α.1 V hV q + β.1 V hV q,
          fun V W hV hWV q => by dsimp only; rw [map_add, α.2.1, β.2.1],
          fun V hV g q => by dsimp only; rw [α.2.2, β.2.2, mul_add]⟩
        zero := ⟨fun _ _ _ => 0,
          fun _ _ _ _ _ => (map_zero _).symm,
          fun _ _ _ _ => (mul_zero _).symm⟩
        neg := fun α => ⟨fun V hV q => -(α.1 V hV q),
          fun V W hV hWV q => by dsimp only; rw [map_neg, α.2.1],
          fun V hV g q => by dsimp only; rw [α.2.2, mul_neg]⟩
        sub := fun α β => ⟨fun V hV q => α.1 V hV q - β.1 V hV q,
          fun V W hV hWV q => by dsimp only; rw [map_sub, α.2.1, β.2.1],
          fun V hV g q => by dsimp only; rw [α.2.2, β.2.2, mul_sub]⟩
        sub_eq_add_neg := fun _ _ => Subtype.ext (funext fun _ => funext fun _ => funext fun _ => sub_eq_add_neg _ _)
        nsmul := fun n α => ⟨fun V hV q => n • α.1 V hV q,
          fun V W hV hWV q => by dsimp only; rw [map_nsmul, α.2.1],
          fun V hV g q => by dsimp only; rw [α.2.2, ← mul_smul_comm]⟩
        nsmul_zero := fun _ => Subtype.ext (funext fun _ => funext fun _ => funext fun _ => zero_nsmul _)
        nsmul_succ := fun _ _ => Subtype.ext (funext fun _ => funext fun _ => funext fun _ => succ_nsmul _ _)
        zsmul := fun n α => ⟨fun V hV q => n • α.1 V hV q,
          fun V W hV hWV q => by dsimp only; rw [map_zsmul, α.2.1],
          fun V hV g q => by dsimp only; rw [α.2.2, ← mul_smul_comm]⟩
        zsmul_zero' := fun _ => Subtype.ext (funext fun _ => funext fun _ => funext fun _ => zero_zsmul _)
        zsmul_succ' := fun n α => Subtype.ext (funext fun V => funext fun hV => funext fun q => by
          show ((Int.ofNat n.succ) • α.1 V hV q) = ((Int.ofNat n) • α.1 V hV q) + α.1 V hV q
          simp only [Int.ofNat_eq_natCast, Nat.cast_succ, add_zsmul, one_zsmul])
        zsmul_neg' := fun n α => Subtype.ext (funext fun V => funext fun hV => funext fun q => by
          show (Int.negSucc n • α.1 V hV q) = -((Int.ofNat n.succ) • α.1 V hV q)
          rw [negSucc_zsmul, Int.ofNat_eq_natCast, natCast_zsmul])
        add_assoc := fun _ _ _ => Subtype.ext (funext fun _ => funext fun _ => funext fun _ => add_assoc _ _ _)
        zero_add := fun _ => Subtype.ext (funext fun _ => funext fun _ => funext fun _ => zero_add _)
        add_zero := fun _ => Subtype.ext (funext fun _ => funext fun _ => funext fun _ => add_zero _)
        neg_add_cancel := fun _ => Subtype.ext (funext fun _ => funext fun _ => funext fun _ => neg_add_cancel _)
        add_comm := fun _ _ => Subtype.ext (funext fun _ => funext fun _ => funext fun _ => add_comm _ _) }
    let L_mod (U : X.Opens) :
        @Module (X.ringCatSheaf.obj.obj (op U)) (L_obj U) _ (L_add U).toAddCommMonoid :=
      letI := L_add U
      { smul := fun r α => ⟨fun V hV q => X.presheaf.map (homOfLE hV).op r * α.1 V hV q,
          fun V W hV hWV q => by
            dsimp only; rw [map_mul, ← α.2.1 V W hV hWV q]; congr 1
            rw [← ConcreteCategory.comp_apply, ← X.presheaf.map_comp]; rfl,
          fun V hV g q => by dsimp only; rw [α.2.2 V hV g q, mul_left_comm]⟩
        one_smul := fun α => Subtype.ext (funext fun V => funext fun hV => funext fun q => by
          show X.presheaf.map (homOfLE hV).op 1 * α.1 V hV q = α.1 V hV q; rw [map_one, one_mul])
        mul_smul := fun r s α => Subtype.ext (funext fun V => funext fun hV => funext fun q => by
          show X.presheaf.map (homOfLE hV).op (r * s) * α.1 V hV q =
            X.presheaf.map (homOfLE hV).op r * (X.presheaf.map (homOfLE hV).op s * α.1 V hV q)
          rw [map_mul, mul_assoc])
        smul_zero := fun r => Subtype.ext (funext fun V => funext fun hV => funext fun q => by
          show X.presheaf.map (homOfLE hV).op r * 0 = 0; rw [mul_zero])
        smul_add := fun r α β => Subtype.ext (funext fun V => funext fun hV => funext fun q => by
          show X.presheaf.map (homOfLE hV).op r * (α.1 V hV q + β.1 V hV q) =
            X.presheaf.map (homOfLE hV).op r * α.1 V hV q + X.presheaf.map (homOfLE hV).op r * β.1 V hV q
          rw [mul_add])
        add_smul := fun r s α => Subtype.ext (funext fun V => funext fun hV => funext fun q => by
          show X.presheaf.map (homOfLE hV).op (r + s) * α.1 V hV q =
            X.presheaf.map (homOfLE hV).op r * α.1 V hV q + X.presheaf.map (homOfLE hV).op s * α.1 V hV q
          rw [map_add, add_mul])
        zero_smul := fun α => Subtype.ext (funext fun V => funext fun hV => funext fun q => by
          show X.presheaf.map (homOfLE hV).op 0 * α.1 V hV q = 0; rw [map_zero, zero_mul]) }
    let L_obj_mod (U : (Opens X.carrier)ᵒᵖ) : ModuleCat.{u} (X.ringCatSheaf.obj.obj U) :=
      @ModuleCat.of (X.ringCatSheaf.obj.obj U) _ (L_obj U.unop) (L_add U.unop) (L_mod U.unop)
    let L_pre : PresheafOfModules.{u} X.ringCatSheaf.obj :=
      { obj := L_obj_mod
        map := fun {U V} f =>
          ModuleCat.ofHom
            (X := L_obj_mod U)
            (Y := (ModuleCat.restrictScalars (X.ringCatSheaf.obj.map f).hom).obj (L_obj_mod V))
            { toFun := fun α => ⟨fun W hW q => α.1 W (hW.trans f.unop.le) q,
                fun W W' hW hW' q => α.2.1 W W' (hW.trans f.unop.le) hW' q,
                fun W hW g q => α.2.2 W (hW.trans f.unop.le) g q⟩
              map_add' := fun _ _ => rfl
              map_smul' := fun r α => Subtype.ext (funext fun W => funext fun hW => funext fun q => by
                change X.presheaf.map (homOfLE (hW.trans f.unop.le)).op r * α.1 W (hW.trans f.unop.le) q =
                  X.presheaf.map (homOfLE hW).op (X.presheaf.map f r) * α.1 W (hW.trans f.unop.le) q
                congr 1; rw [← ConcreteCategory.comp_apply, ← X.presheaf.map_comp]; rfl) }
        map_id := fun U => by ext α; rfl
        map_comp := fun {U V W} f g => by ext α; rfl }
    have hL_sheaf : Presheaf.IsSheaf J L_pre.presheaf :=
      (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing L_pre.presheaf).mpr fun ι U sf hcompat => by
        let W : X.Opens := iSup U
        have hV_glue : ∀ (V : X.Opens) (hV : V ≤ W) (q : Q.sheaf.obj.obj (op V)),
            ∃! a : Γ(X, V), ∀ k : ι,
              X.presheaf.map (homOfLE (inf_le_left : V ⊓ U k ≤ V)).op a =
                (sf k).1 (V ⊓ U k) inf_le_right (Q.sheaf.obj.map (homOfLE inf_le_left).op q) := by
          intro V hV q
          let Vk : ι → X.Opens := fun k => V ⊓ U k
          have hV_cov : V ≤ iSup Vk := fun x hx => by
            rw [Opens.mem_iSup]; obtain ⟨k, hk⟩ := Opens.mem_iSup.mp (hV hx); exact ⟨k, hx, hk⟩
          have hcompat_a : TopCat.Presheaf.IsCompatible X.presheaf Vk
              (fun k => (sf k).1 (Vk k) inf_le_right (Q.sheaf.obj.map (homOfLE inf_le_left).op q)) := by
            intro k l
            dsimp only [Opens.infLELeft, Opens.infLERight]
            have h1 := (sf k).2.1 (Vk k) (Vk k ⊓ Vk l) inf_le_right inf_le_left
              (Q.sheaf.obj.map (homOfLE inf_le_left).op q)
            have h2 := (sf l).2.1 (Vk l) (Vk k ⊓ Vk l) inf_le_right inf_le_right
              (Q.sheaf.obj.map (homOfLE inf_le_left).op q)
            rw [← h1, ← h2]
            have hq_eq : Q.sheaf.obj.map (homOfLE (inf_le_left : Vk k ⊓ Vk l ≤ Vk k)).op
                  (Q.sheaf.obj.map (homOfLE (inf_le_left : Vk k ≤ V)).op q) =
                Q.sheaf.obj.map (homOfLE (inf_le_right : Vk k ⊓ Vk l ≤ Vk l)).op
                  (Q.sheaf.obj.map (homOfLE (inf_le_left : Vk l ≤ V)).op q) := by
              rw [← ConcreteCategory.comp_apply, ← Q.sheaf.obj.map_comp,
                ← ConcreteCategory.comp_apply, ← Q.sheaf.obj.map_comp]; rfl
            rw [hq_eq]
            exact congrFun (congrFun (congrFun (congrArg Subtype.val (hcompat k l))
              (Vk k ⊓ Vk l)) (le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right)))
              (Q.sheaf.obj.map (homOfLE (inf_le_right : Vk k ⊓ Vk l ≤ Vk l)).op
                (Q.sheaf.obj.map (homOfLE (inf_le_left : Vk l ≤ V)).op q))
          exact hRing_glue X.sheaf Vk V (fun k => homOfLE inf_le_left) hV_cov _ hcompat_a
        let α : L_obj W :=
          ⟨fun V hV q => (hV_glue V hV q).choose,
           fun V V' hV hV' q => by
             let V'k : ι → X.Opens := fun k => V' ⊓ U k
             have hV'_cov : V' ≤ iSup V'k := fun x hx => by
               rw [Opens.mem_iSup]; obtain ⟨k, hk⟩ := Opens.mem_iSup.mp (hV (hV' hx)); exact ⟨k, hx, hk⟩
             apply hRing_eq X.sheaf V'k V' (fun k => homOfLE inf_le_left) hV'_cov
             intro k
             change X.presheaf.map (homOfLE (inf_le_left : V' ⊓ U k ≤ V')).op
                 (hV_glue V' (hV'.trans hV) (Q.sheaf.obj.map (homOfLE hV').op q)).choose =
               X.presheaf.map (homOfLE (inf_le_left : V' ⊓ U k ≤ V')).op
                 (X.presheaf.map (homOfLE hV').op (hV_glue V hV q).choose)
             rw [(hV_glue V' (hV'.trans hV) (Q.sheaf.obj.map (homOfLE hV').op q)).choose_spec.1 k]
             have hinc : V' ⊓ U k ≤ V ⊓ U k := inf_le_inf_right (U k) hV'
             have hstep : X.presheaf.map (homOfLE (inf_le_left : V' ⊓ U k ≤ V')).op
                 (X.presheaf.map (homOfLE hV').op ((hV_glue V hV q).choose)) =
                 X.presheaf.map (homOfLE hinc).op
                   (X.presheaf.map (homOfLE (inf_le_left : V ⊓ U k ≤ V)).op (hV_glue V hV q).choose) := by
               rw [← ConcreteCategory.comp_apply, ← X.presheaf.map_comp,
                 ← ConcreteCategory.comp_apply, ← X.presheaf.map_comp]; rfl
             rw [hstep, (hV_glue V hV q).choose_spec.1 k, ← (sf k).2.1 (V ⊓ U k) (V' ⊓ U k) inf_le_right hinc]
             rw [← ConcreteCategory.comp_apply, ← Q.sheaf.obj.map_comp,
               ← ConcreteCategory.comp_apply, ← Q.sheaf.obj.map_comp]; rfl,
           fun V hV g q => by
             let Vk : ι → X.Opens := fun k => V ⊓ U k
             have hV_cov : V ≤ iSup Vk := fun x hx => by
               rw [Opens.mem_iSup]; obtain ⟨k, hk⟩ := Opens.mem_iSup.mp (hV hx); exact ⟨k, hx, hk⟩
             apply hRing_eq X.sheaf Vk V (fun k => homOfLE inf_le_left) hV_cov
             intro k
             change X.presheaf.map (homOfLE (inf_le_left : V ⊓ U k ≤ V)).op
                 (hV_glue V hV (eX V g • q)).choose =
               X.presheaf.map (homOfLE (inf_le_left : V ⊓ U k ≤ V)).op
                 ((↑(g⁻¹) : Γ(X, V)) * (hV_glue V hV q).choose)
             rw [(hV_glue V hV (eX V g • q)).choose_spec.1 k, map_mul,
               (hV_glue V hV q).choose_spec.1 k, Q.map_smul, heX_map (homOfLE inf_le_left) g,
               (sf k).2.2 (Vk k) inf_le_right]; rfl⟩
        refine ⟨α, fun k => ?_, fun β hβ => ?_⟩
        · apply Subtype.ext; funext V hV q
          have hV' : V ⊓ U k = V := inf_eq_left.mpr hV
          have hspec' := congrArg (X.presheaf.map (eqToHom hV'.symm).op)
            ((hV_glue V (hV.trans (Opens.leISup U k).le) q).choose_spec.1 k)
          rw [← ConcreteCategory.comp_apply, ← X.presheaf.map_comp] at hspec'
          have hlhs : X.presheaf.map ((homOfLE (inf_le_left : V ⊓ U k ≤ V)).op ≫ (eqToHom hV'.symm).op)
              (hV_glue V (hV.trans (Opens.leISup U k).le) q).choose =
              (hV_glue V (hV.trans (Opens.leISup U k).le) q).choose := by
            have : (homOfLE (inf_le_left : V ⊓ U k ≤ V)).op ≫ (eqToHom hV'.symm).op = 𝟙 _ :=
              Subsingleton.elim _ _
            rw [this, X.presheaf.map_id, ConcreteCategory.id_apply]
          rw [hlhs] at hspec'
          rw [show (L_pre.presheaf.map (Opens.leISup U k).op α).1 V hV q =
            (hV_glue V (hV.trans (Opens.leISup U k).le) q).choose from rfl, hspec']
          have hnat := (sf k).2.1 (V ⊓ U k) V inf_le_right (eqToHom hV'.symm).le
            (Q.sheaf.obj.map (homOfLE inf_le_left).op q)
          have heq_hom : eqToHom hV'.symm = homOfLE (eqToHom hV'.symm).le := rfl
          rw [heq_hom, ← hnat, ← ConcreteCategory.comp_apply, ← Q.sheaf.obj.map_comp]
          have : (homOfLE (inf_le_left : V ⊓ U k ≤ V)).op ≫ (homOfLE (eqToHom hV'.symm).le).op = 𝟙 _ :=
            Subsingleton.elim _ _
          rw [this, Q.sheaf.obj.map_id, ConcreteCategory.id_apply]
        · apply Subtype.ext; funext V hV q
          apply (hV_glue V hV q).choose_spec.2 (β.1 V hV q)
          intro k; rw [← β.2.1 V (V ⊓ U k) hV inf_le_left q, ← hβ k]; rfl
    let L : X.Modules := ⟨L_pre, hL_sheaf⟩
    let s₀ (U : X.Opens) (q₀ : Q.sheaf.obj.obj (op U)) : Γ(L, U) :=
      ⟨fun V hV q => (↑((unitDiff (Q.sheaf.obj.map (homOfLE hV).op q₀) q)⁻¹) : Γ(X, V)),
       fun V W hV hWV q => by
         dsimp only
         have h1 : Q.sheaf.obj.map (homOfLE (hWV.trans hV)).op q₀ =
             Q.sheaf.obj.map (homOfLE hWV).op (Q.sheaf.obj.map (homOfLE hV).op q₀) := by
           rw [← ConcreteCategory.comp_apply, ← Q.sheaf.obj.map_comp]; rfl
         rw [h1, unitDiff_map hWV, ← map_inv]; rfl,
       fun V hV g q => by dsimp only; rw [unitDiff_mul, mul_inv, Units.val_mul, mul_comm]⟩
    have hL_eval_smul : ∀ {U V : X.Opens} (hVU : V ≤ U) (q₀ : Q.sheaf.obj.obj (op U)) (r : Γ(X, V)),
        (r • L.presheaf.map (homOfLE hVU).op (s₀ U q₀)).1 V le_rfl
          (Q.sheaf.obj.map (homOfLE hVU).op q₀) = r := by
      intro U V hVU q₀ r
      change X.presheaf.map (homOfLE (le_refl V)).op r *
          (↑((unitDiff (Q.sheaf.obj.map (homOfLE (le_rfl.trans hVU)).op q₀)
            (Q.sheaf.obj.map (homOfLE hVU).op q₀))⁻¹) : Γ(X, V)) = r
      have hr : X.presheaf.map (homOfLE (le_refl V)).op r = r := by
        have : homOfLE (le_refl V) = 𝟙 V := rfl
        rw [this, op_id, X.presheaf.map_id, ConcreteCategory.id_apply]
      rw [hr, unitDiff_self, inv_one, Units.val_one, mul_one]
    have hL_coord_le : ∀ {U V : X.Opens} (hVU : V ≤ U) (q₀ : Q.sheaf.obj.obj (op U)) (α : Γ(L, V)),
        α = (α.1 V le_rfl (Q.sheaf.obj.map (homOfLE hVU).op q₀)) •
          L.presheaf.map (homOfLE hVU).op (s₀ U q₀) := by
      intro U V hVU q₀ α
      apply Subtype.ext; funext W hWV q
      let qref : Q.sheaf.obj.obj (op W) := Q.sheaf.obj.map (homOfLE (hWV.trans hVU)).op q₀
      let g : Γ(X, W)ˣ := unitDiff qref q
      have hq : eX W g • qref = q := unitDiff_smul qref q
      have hqref_eq : qref = Q.sheaf.obj.map (homOfLE hWV).op
          (Q.sheaf.obj.map (homOfLE hVU).op q₀) := by
        dsimp only [qref]; rw [← ConcreteCategory.comp_apply, ← Q.sheaf.obj.map_comp]; rfl
      change α.1 W hWV q = X.presheaf.map (homOfLE hWV).op
        (α.1 V le_rfl (Q.sheaf.obj.map (homOfLE hVU).op q₀)) * (↑(g⁻¹) : Γ(X, W))
      rw [← hq, α.2.2 W hWV g qref, hqref_eq, ← α.2.1 V W le_rfl hWV, mul_comm]
    have hL_inv : TauCeti.SheafOfModules.IsInvertible (R := X.ringCatSheaf) L := by
      refine (TauCeti.AlgebraicGeometry.SheafOfModules.LocalTrivializations.ofIsOpenCover X
        (fun k : ιQ => k.1) hQ_cover fun k => ?_).isInvertible
      let sec : (L.over k.1).sections :=
        PresheafOfModules.sectionsMk
          (fun W => L.presheaf.map W.unop.hom.op (s₀ k.1 k.2.some))
          (fun {W₁ W₂} f => by
            change L.presheaf.map f.unop.left.op (L.presheaf.map W₁.unop.hom.op (s₀ k.1 k.2.some)) =
              L.presheaf.map W₂.unop.hom.op (s₀ k.1 k.2.some)
            rw [← ConcreteCategory.comp_apply, ← L.presheaf.map_comp]; rfl)
      have hiso : IsIso ((L.over k.1).unitHomEquiv.symm sec) := by
        apply TauCeti.SheafOfModules.isIso_unitHomEquiv_symm
        intro W
        constructor
        · intro r₁ r₂ hr
          rw [← hL_eval_smul W.unop.hom.le k.2.some r₁, ← hL_eval_smul W.unop.hom.le k.2.some r₂]
          exact congrArg (fun α : Γ(L, W.unop.left) =>
            α.1 W.unop.left le_rfl (Q.sheaf.obj.map (homOfLE W.unop.hom.le).op k.2.some)) hr
        · intro α
          exact ⟨α.1 W.unop.left le_rfl (Q.sheaf.obj.map (homOfLE W.unop.hom.le).op k.2.some),
            (hL_coord_le W.unop.hom.le k.2.some α).symm⟩
      exact asIso ((L.over k.1).unitHomEquiv.symm sec)
    refine ⟨L, s₀, fun U q α => α.1 U le_rfl q, hL_inv, ?_, fun _ _ _ _ => rfl, ?_, ?_,
      fun U g q α => α.2.2 U le_rfl g q⟩
    · intro U q
      change (↑((unitDiff (Q.sheaf.obj.map (homOfLE (le_refl U)).op q) q)⁻¹) : Γ(X, U)) = 1
      have hq : Q.sheaf.obj.map (homOfLE (le_refl U)).op q = q := by
        have : homOfLE (le_refl U) = 𝟙 U := rfl
        rw [this, op_id, Q.sheaf.obj.map_id, ConcreteCategory.id_apply]
      rw [hq, unitDiff_self, inv_one, Units.val_one]
    · intro U q r α
      change X.presheaf.map (homOfLE (le_refl U)).op r * α.1 U le_rfl q = r * α.1 U le_rfl q
      have hr : X.presheaf.map (homOfLE (le_refl U)).op r = r := by
        have : homOfLE (le_refl U) = 𝟙 U := rfl
        rw [this, op_id, X.presheaf.map_id, ConcreteCategory.id_apply]
      rw [hr]
    · intro U V f q α
      have hf : f = homOfLE f.le := rfl
      rw [hf]
      exact α.2.1 U V le_rfl f.le q
  obtain ⟨L, s₀, eval, hL_inv, heval_s₀, heval_add, heval_smul, heval_map, heval_act⟩ := hL_data
  -- Step 5: Construct `Φ : L ⟶ pushforward i M` and its adjoint `Φsharp : pullback i L ⟶ M`,
  -- then recognize `Φsharp` as an isomorphism via `Scheme.Modules.isIso_of_forall_exists_bijective_smul`.
  have hcov_X : ∀ U : X.Opens, i ⁻¹ᵁ U ≤ iSup (fun k : ιQ => i ⁻¹ᵁ (U ⊓ k.1)) := fun U z hz => by
    rw [Opens.mem_iSup]
    obtain ⟨k, hk⟩ := Opens.mem_iSup.mp (hQ_cover.iSup_eq_top.symm ▸ Opens.mem_top (i.base z))
    exact ⟨k, hz, hk⟩
  let PL : Z.Modules := (Scheme.Modules.pullback i).obj L
  have hΦ_data : ∃ (Φsharp : PL ⟶ M),
      ∀ (U : X.Opens) (q₀ : Q.sheaf.obj.obj (op U)),
        Φsharp.app (i ⁻¹ᵁ U) (i.pullbackSections L U (s₀ U q₀)) = sM U q₀ := by
    have hΦ_indep : ∀ {V : X.Opens} (β : Γ(L, V)) (q₁ q₂ : Q.sheaf.obj.obj (op V)),
        i.app V (eval V q₁ β) • sM V q₁ = i.app V (eval V q₂ β) • sM V q₂ := by
      intro V β q₁ q₂
      let g := unitDiff q₁ q₂
      rw [← unitDiff_smul q₁ q₂, heval_act V g q₁ β, hsM_smul V g q₁, smul_smul, ← map_mul,
        mul_comm (↑(g⁻¹) : Γ(X, V)), mul_assoc, Units.inv_mul, mul_one]
    have hi_nat : ∀ {U V : X.Opens} (f : V ⟶ U) (r : Γ(X, U)),
        Z.presheaf.map ((Opens.map i.base).map f).op (i.app U r) =
          i.app V (X.presheaf.map f.op r) :=
      fun f r => (ConcreteCategory.congr_hom (i.c.naturality f.op) r).symm
    have hΦ_glue : ∀ (U : X.Opens) (α : Γ(L, U)),
        ∃! m : Γ(M, i ⁻¹ᵁ U), ∀ k : ιQ,
          M.presheaf.map ((Opens.map i.base).map (homOfLE (inf_le_left : U ⊓ k.1 ≤ U))).op m =
            i.app (U ⊓ k.1) (eval (U ⊓ k.1)
                (Q.sheaf.obj.map (homOfLE (inf_le_right : U ⊓ k.1 ≤ k.1)).op k.2.some)
                (L.presheaf.map (homOfLE (inf_le_left : U ⊓ k.1 ≤ U)).op α)) •
              sM (U ⊓ k.1) (Q.sheaf.obj.map (homOfLE (inf_le_right : U ⊓ k.1 ≤ k.1)).op k.2.some) := by
      intro U α
      let Vk : ιQ → Z.Opens := fun k => i ⁻¹ᵁ (U ⊓ k.1)
      have hcompat : TopCat.Presheaf.IsCompatible M.presheaf Vk (fun k =>
          i.app (U ⊓ k.1) (eval (U ⊓ k.1)
              (Q.sheaf.obj.map (homOfLE (inf_le_right : U ⊓ k.1 ≤ k.1)).op k.2.some)
              (L.presheaf.map (homOfLE (inf_le_left : U ⊓ k.1 ≤ U)).op α)) •
            sM (U ⊓ k.1) (Q.sheaf.obj.map (homOfLE (inf_le_right : U ⊓ k.1 ≤ k.1)).op k.2.some)) := by
        intro k l
        let Wkl : X.Opens := (U ⊓ k.1) ⊓ (U ⊓ l.1)
        have hkl : Wkl ≤ U := inf_le_left.trans inf_le_left
        rw [Scheme.Modules.map_smul, Scheme.Modules.map_smul]
        change Z.presheaf.map ((Opens.map i.base).map (homOfLE (inf_le_left : Wkl ≤ U ⊓ k.1))).op
              (i.app (U ⊓ k.1) (eval (U ⊓ k.1)
                (Q.sheaf.obj.map (homOfLE (inf_le_right : U ⊓ k.1 ≤ k.1)).op k.2.some)
                (L.presheaf.map (homOfLE (inf_le_left : U ⊓ k.1 ≤ U)).op α))) •
            M.presheaf.map ((Opens.map i.base).map (homOfLE (inf_le_left : Wkl ≤ U ⊓ k.1))).op
              (sM (U ⊓ k.1) (Q.sheaf.obj.map (homOfLE (inf_le_right : U ⊓ k.1 ≤ k.1)).op k.2.some)) =
          Z.presheaf.map ((Opens.map i.base).map (homOfLE (inf_le_right : Wkl ≤ U ⊓ l.1))).op
              (i.app (U ⊓ l.1) (eval (U ⊓ l.1)
                (Q.sheaf.obj.map (homOfLE (inf_le_right : U ⊓ l.1 ≤ l.1)).op l.2.some)
                (L.presheaf.map (homOfLE (inf_le_left : U ⊓ l.1 ≤ U)).op α))) •
            M.presheaf.map ((Opens.map i.base).map (homOfLE (inf_le_right : Wkl ≤ U ⊓ l.1))).op
              (sM (U ⊓ l.1) (Q.sheaf.obj.map (homOfLE (inf_le_right : U ⊓ l.1 ≤ l.1)).op l.2.some))
        rw [hi_nat (homOfLE (inf_le_left : Wkl ≤ U ⊓ k.1)),
          hi_nat (homOfLE (inf_le_right : Wkl ≤ U ⊓ l.1)),
          hsM_nat (homOfLE (inf_le_left : Wkl ≤ U ⊓ k.1)),
          hsM_nat (homOfLE (inf_le_right : Wkl ≤ U ⊓ l.1)),
          ← heval_map (homOfLE (inf_le_left : Wkl ≤ U ⊓ k.1)),
          ← heval_map (homOfLE (inf_le_right : Wkl ≤ U ⊓ l.1))]
        have hL1 : L.presheaf.map (homOfLE (inf_le_left : Wkl ≤ U ⊓ k.1)).op
            (L.presheaf.map (homOfLE (inf_le_left : U ⊓ k.1 ≤ U)).op α) =
            L.presheaf.map (homOfLE hkl).op α := by
          rw [← ConcreteCategory.comp_apply, ← L.presheaf.map_comp]; rfl
        have hL2 : L.presheaf.map (homOfLE (inf_le_right : Wkl ≤ U ⊓ l.1)).op
            (L.presheaf.map (homOfLE (inf_le_left : U ⊓ l.1 ≤ U)).op α) =
            L.presheaf.map (homOfLE hkl).op α := by
          rw [← ConcreteCategory.comp_apply, ← L.presheaf.map_comp]; rfl
        rw [hL1, hL2]
        exact hΦ_indep (L.presheaf.map (homOfLE hkl).op α) _ _
      exact hAb_glue M.presheaf M.isSheaf Vk (i ⁻¹ᵁ U)
        (fun k => (Opens.map i.base).map (homOfLE inf_le_left)) (hcov_X U) _ hcompat
    let Φ_fun (U : X.Opens) (α : Γ(L, U)) : Γ(M, i ⁻¹ᵁ U) := (hΦ_glue U α).choose
    have hΦ_restrict : ∀ {U V : X.Opens} (hV : V ≤ U) (α : Γ(L, U)) (q : Q.sheaf.obj.obj (op V)),
        M.presheaf.map ((Opens.map i.base).map (homOfLE hV)).op (Φ_fun U α) =
          i.app V (eval V q (L.presheaf.map (homOfLE hV).op α)) • sM V q := by
      intro U V hV α q
      let k : ιQ := ⟨V, ⟨q⟩⟩
      have hUV : U ⊓ V = V := inf_eq_right.mpr hV
      have hspec' := congrArg (M.presheaf.map ((Opens.map i.base).map (eqToHom hUV.symm)).op)
        ((hΦ_glue U α).choose_spec.1 k)
      rw [← ConcreteCategory.comp_apply, ← M.presheaf.map_comp, Scheme.Modules.map_smul] at hspec'
      have hlhs : M.presheaf.map (((Opens.map i.base).map (homOfLE (inf_le_left : U ⊓ V ≤ U))).op ≫
          ((Opens.map i.base).map (eqToHom hUV.symm)).op) (Φ_fun U α) =
          M.presheaf.map ((Opens.map i.base).map (homOfLE hV)).op (Φ_fun U α) := by congr 2
      rw [hlhs] at hspec'; rw [hspec']
      rw [hi_nat (eqToHom hUV.symm), hsM_nat (eqToHom hUV.symm), ← heval_map (eqToHom hUV.symm)]
      have hL' : L.presheaf.map (eqToHom hUV.symm).op
          (L.presheaf.map (homOfLE (inf_le_left : U ⊓ V ≤ U)).op α) =
          L.presheaf.map (homOfLE hV).op α := by
        rw [← ConcreteCategory.comp_apply, ← L.presheaf.map_comp]; rfl
      rw [hL']
      exact hΦ_indep (L.presheaf.map (homOfLE hV).op α) _ q
    let Φ : L ⟶ (Scheme.Modules.pushforward i).obj M :=
      ⟨{ app := fun U =>
          ModuleCat.ofHom
            (X := L.val.obj U)
            (Y := ((Scheme.Modules.pushforward i).obj M).val.obj U)
            { toFun := Φ_fun U.unop
              map_add' := fun α β => by
                let α' : Γ(L, U.unop) := α
                let β' : Γ(L, U.unop) := β
                apply hAb_eq M.presheaf M.isSheaf (fun k : ιQ => i ⁻¹ᵁ (U.unop ⊓ k.1)) (i ⁻¹ᵁ U.unop)
                  (fun k => (Opens.map i.base).map (homOfLE inf_le_left)) (hcov_X U.unop)
                intro k
                let q := Q.sheaf.obj.map (homOfLE (inf_le_right : U.unop ⊓ k.1 ≤ k.1)).op k.2.some
                change M.presheaf.map ((Opens.map i.base).map (homOfLE (inf_le_left : U.unop ⊓ k.1 ≤ U.unop))).op
                    (Φ_fun U.unop (α' + β')) =
                  M.presheaf.map ((Opens.map i.base).map (homOfLE (inf_le_left : U.unop ⊓ k.1 ≤ U.unop))).op
                    (Φ_fun U.unop α' + Φ_fun U.unop β')
                rw [map_add, hΦ_restrict inf_le_left (α' + β') q, hΦ_restrict inf_le_left α' q,
                  hΦ_restrict inf_le_left β' q, map_add, heval_add, map_add, add_smul]
              map_smul' := fun r α => by
                let r' : Γ(X, U.unop) := r
                let α' : Γ(L, U.unop) := α
                apply hAb_eq M.presheaf M.isSheaf (fun k : ιQ => i ⁻¹ᵁ (U.unop ⊓ k.1)) (i ⁻¹ᵁ U.unop)
                  (fun k => (Opens.map i.base).map (homOfLE inf_le_left)) (hcov_X U.unop)
                intro k
                let q := Q.sheaf.obj.map (homOfLE (inf_le_right : U.unop ⊓ k.1 ≤ k.1)).op k.2.some
                change M.presheaf.map ((Opens.map i.base).map (homOfLE (inf_le_left : U.unop ⊓ k.1 ≤ U.unop))).op
                    (Φ_fun U.unop (r' • α')) =
                  M.presheaf.map ((Opens.map i.base).map (homOfLE (inf_le_left : U.unop ⊓ k.1 ≤ U.unop))).op
                    (i.app U.unop r' • Φ_fun U.unop α')
                rw [Scheme.Modules.map_smul, hΦ_restrict inf_le_left (r' • α') q,
                  hΦ_restrict inf_le_left α' q, Scheme.Modules.map_smul, heval_smul, map_mul, smul_smul,
                  hi_nat (homOfLE inf_le_left) r'] }
         naturality := fun {U V} f => by
           ext α
           let α' : Γ(L, U.unop) := α
           apply hAb_eq M.presheaf M.isSheaf (fun k : ιQ => i ⁻¹ᵁ (V.unop ⊓ k.1)) (i ⁻¹ᵁ V.unop)
             (fun k => (Opens.map i.base).map (homOfLE inf_le_left)) (hcov_X V.unop)
           intro k
           let q := Q.sheaf.obj.map (homOfLE (inf_le_right : V.unop ⊓ k.1 ≤ k.1)).op k.2.some
           change M.presheaf.map ((Opens.map i.base).map (homOfLE (inf_le_left : V.unop ⊓ k.1 ≤ V.unop))).op
               (Φ_fun V.unop (L.presheaf.map f α')) =
             M.presheaf.map ((Opens.map i.base).map (homOfLE (inf_le_left : V.unop ⊓ k.1 ≤ V.unop))).op
               (M.presheaf.map ((Opens.map i.base).map f.unop).op (Φ_fun U.unop α'))
           have hLcomp : L.presheaf.map (homOfLE (inf_le_left : V.unop ⊓ k.1 ≤ V.unop)).op
               (L.presheaf.map f α') =
               L.presheaf.map (homOfLE (inf_le_left.trans f.unop.le)).op α' := by
             rw [← ConcreteCategory.comp_apply, ← L.presheaf.map_comp]; rfl
           have hMcomp : M.presheaf.map ((Opens.map i.base).map (homOfLE (inf_le_left : V.unop ⊓ k.1 ≤ V.unop))).op
               (M.presheaf.map ((Opens.map i.base).map f.unop).op (Φ_fun U.unop α')) =
               M.presheaf.map ((Opens.map i.base).map (homOfLE (inf_le_left.trans f.unop.le))).op
                 (Φ_fun U.unop α') := by
             rw [← ConcreteCategory.comp_apply, ← M.presheaf.map_comp]; rfl
           rw [hMcomp, hΦ_restrict inf_le_left (L.presheaf.map f α') q,
             hΦ_restrict (inf_le_left.trans f.unop.le) α' q, hLcomp] }⟩
    let Φsharp : PL ⟶ M := ((Scheme.Modules.pullbackPushforwardAdjunction i).homEquiv L M).symm Φ
    have hΦsharp_pullback : ∀ (U : X.Opens) (α : Γ(L, U)),
        Φsharp.app (i ⁻¹ᵁ U) (i.pullbackSections L U α) = Φ_fun U α := by
      intro U α
      have h := Scheme.Modules.pullbackPushforwardAdjunction_homEquiv_app_apply i Φsharp U α
      rw [Equiv.apply_symm_apply] at h
      exact h.symm
    refine ⟨Φsharp, fun U q₀ => ?_⟩
    rw [hΦsharp_pullback]
    have h := hΦ_restrict (le_refl U) (s₀ U q₀) q₀
    have hidM : M.presheaf.map ((Opens.map i.base).map (homOfLE (le_refl U))).op
        (Φ_fun U (s₀ U q₀)) = Φ_fun U (s₀ U q₀) := by
      have : (Opens.map i.base).map (homOfLE (le_refl U)) = 𝟙 _ := rfl
      rw [this, op_id, M.presheaf.map_id, ConcreteCategory.id_apply]
    have hidL : L.presheaf.map (homOfLE (le_refl U)).op (s₀ U q₀) = s₀ U q₀ := by
      have : homOfLE (le_refl U) = 𝟙 U := rfl
      rw [this, op_id, L.presheaf.map_id, ConcreteCategory.id_apply]
    rw [hidM, hidL, heval_s₀ U q₀, map_one, one_smul] at h
    exact h
  obtain ⟨Φsharp, hΦsharp_s₀⟩ := hΦ_data
  have : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X L := hL_inv
  have : IsIso Φsharp := by
    apply Scheme.Modules.isIso_of_forall_exists_bijective_smul
    intro z
    obtain ⟨k, hk⟩ := Opens.mem_iSup.mp (hQ_cover.iSup_eq_top.symm ▸ Opens.mem_top (i.base z))
    refine ⟨i ⁻¹ᵁ k.1, hk, i.pullbackSections L k.1 (s₀ k.1 k.2.some), fun W j => ?_⟩
    rw [hΦsharp_s₀ k.1 k.2.some]
    exact hsM_basis k.1 k.2.some W j.le
  exact ⟨L, hL_inv, ⟨asIso Φsharp⟩⟩

end HodgeAtoms
