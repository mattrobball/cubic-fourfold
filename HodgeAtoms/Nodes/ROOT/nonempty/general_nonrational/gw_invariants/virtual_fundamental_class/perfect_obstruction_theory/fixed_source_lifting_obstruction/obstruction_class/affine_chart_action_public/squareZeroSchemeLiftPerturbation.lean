module

public import HodgeAtoms.Nodes.«def».c.square_zero_thickening
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».construction_public.schemeDifferentialPair
public import TauCeti.AlgebraicGeometry.IdealSheaf.Sequence
public import TauCeti.AlgebraicGeometry.IdealSheaf.Pullback
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.determinant_line_bundle.pullback_iso.exists.exterior_unit_is_iso.pullback_stalk
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.universal_stable_map_curve_relative_differential_sheaf_public.sheafDifferentialPair_universal
import TauCeti.AlgebraicGeometry.IdealSheaf.TensorProduct
import TauCeti.AlgebraicGeometry.Modules.Stalk
import TauCeti.AlgebraicGeometry.Morphisms.Thickening
import TauCeti.Topology.Sheaves.Stalks.Support
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.StalkwiseExactness
import StacksFrontier.AlgebraicGeometry.Thickenings.SquareZeroPerturbation
import TauCeti.AlgebraicGeometry.Morphisms.FormallySmooth.Lift.Torsor
import StacksFrontier.AlgebraicGeometry.Morphisms.Differentials.Comorphism
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory MonoidalClosed
  TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
  HodgeAtoms.Nodes.«def».c.square_zero_thickening

namespace HodgeAtoms.Stack

universe u

variable {B T T' Y : Scheme.{u}}
    (i : T ⟶ T') (q : Y ⟶ B)

/-- At a point of a closed immersion, a stalk killed by the kernel of the
stalk map is identified with the stalk of the pullback, carrying each
section germ to its pullback-unit germ. -/
private theorem squareZero_unit_stalk_bijective
    {V V' : Scheme.{u}} (k : V ⟶ V') [IsClosedImmersion k] (M : V'.Modules) (x : V) :
    letI : Algebra (V'.presheaf.stalk (k x)) (V.presheaf.stalk x) :=
      (k.stalkMap x).hom.toAlgebra
    letI : Module (V'.presheaf.stalk (k x)) (M.presheaf.stalk (k x)) :=
      PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
        (R := V'.presheaf) M.val (k x)
    letI : Module (V.presheaf.stalk x)
        (((Scheme.Modules.pullback k).obj M).presheaf.stalk x) :=
      PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
        (R := V.presheaf) (((Scheme.Modules.pullback k).obj M).val) x
    (∀ r : V'.presheaf.stalk (k x), (k.stalkMap x).hom r = 0 →
      ∀ m : M.presheaf.stalk (k x), r • m = 0) →
    ∃ e : M.presheaf.stalk (k x) ≃ ((Scheme.Modules.pullback k).obj M).presheaf.stalk x,
      ∀ (U : V'.Opens) (hx : k x ∈ U) (s : M.val.obj (.op U)),
        e (M.presheaf.germ U (k x) hx s) =
          ((Scheme.Modules.pullback k).obj M).presheaf.germ (k ⁻¹ᵁ U) x hx
            ((Scheme.Modules.Hom.app
              ((Scheme.Modules.pullbackPushforwardAdjunction k).unit.app M) U) s) := by
  intro hkill
  letI : Algebra (V'.presheaf.stalk (k x)) (V.presheaf.stalk x) :=
    (k.stalkMap x).hom.toAlgebra
  letI : Module (V'.presheaf.stalk (k x)) (M.presheaf.stalk (k x)) :=
    PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
      (R := V'.presheaf) M.val (k x)
  letI : Module (V.presheaf.stalk x)
      (((Scheme.Modules.pullback k).obj M).presheaf.stalk x) :=
    PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
      (R := V.presheaf) (((Scheme.Modules.pullback k).obj M).val) x
  haveI : SurjectiveOnStalks k := IsClosedImmersion.toSurjectiveOnStalks
  have hsurj : Function.Surjective
      (algebraMap (V'.presheaf.stalk (k x)) (V.presheaf.stalk x)) := by
    intro y
    obtain ⟨r, hr⟩ := SurjectiveOnStalks.stalkMap_surjective k x y
    refine ⟨r, ?_⟩
    rw [RingHom.algebraMap_toAlgebra]
    exact hr
  have hann : RingHom.ker
        (algebraMap (V'.presheaf.stalk (k x)) (V.presheaf.stalk x)) ≤
      Module.annihilator (V'.presheaf.stalk (k x)) (M.presheaf.stalk (k x)) := by
    intro r hr
    rw [Module.mem_annihilator]
    intro m
    have h0 := RingHom.mem_ker.mp hr
    rw [RingHom.algebraMap_toAlgebra] at h0
    exact hkill r h0 m
  have hbij := TensorProduct.mk_one_bijective_of_ker_le_annihilator hsurj hann
  obtain ⟨ψ, hψ⟩ := HodgeAtoms.modulePullbackStalk k M x
  refine ⟨(Equiv.ofBijective
    (fun m : M.presheaf.stalk (k x) =>
      (1 : V.presheaf.stalk x) ⊗ₜ[V'.presheaf.stalk (k x)] m) hbij).trans
      ψ.symm.toEquiv, ?_⟩
  intro U hx s
  show ψ.symm ((1 : V.presheaf.stalk x) ⊗ₜ[V'.presheaf.stalk (k x)]
    (M.presheaf.germ U (k x) hx s)) = _
  rw [← hψ U hx s]
  exact LinearEquiv.symm_apply_apply ψ _

/-- For a square-zero thickening, the unit of the ideal sheaf into its
pullback-pushforward is an isomorphism. -/
theorem squareZero_unit_isIso
    {V V' : Scheme.{u}} (k : V ⟶ V') (hk : IsSquareZeroThickening k)
    (I : V'.IdealSheafData) (hI : k.ker = I) :
    IsIso ((Scheme.Modules.pullbackPushforwardAdjunction k).unit.app I.sheaf) := by
  haveI : IsClosedImmersion k := hk.1
  have hsq : k.ker ^ 2 = 0 := hk.2
  have hnil : IsNilpotent k.ker := ⟨2, hsq⟩
  haveI : TauCeti.AlgebraicGeometry.IsThickening k :=
    TauCeti.AlgebraicGeometry.isThickening_of_isNilpotent_ker k hnil
  have hsurj : Function.Surjective k := Surjective.surj
  have hann : ∀ x : V,
      (∀ r : V'.presheaf.stalk (k x), (k.stalkMap x).hom r = 0 →
        ∀ m : I.sheaf.presheaf.stalk (k x), r • m = 0) := by
    intro x r hr m
    obtain ⟨U, hxU, a, rfl⟩ := V'.presheaf.exists_germ_eq r
    obtain ⟨W, hxW, t, rfl⟩ := I.sheaf.presheaf.exists_germ_eq m
    obtain ⟨Z, hZaff, hxZ, hZUW⟩ := exists_isAffineOpen_mem_and_subset (x := k x)
      (U := U ⊓ W) ⟨hxU, hxW⟩
    have hZU : Z ≤ U := fun y hy => (hZUW hy).1
    have hZW : Z ≤ W := fun y hy => (hZUW hy).2
    rw [← V'.presheaf.germ_res_apply (homOfLE hZU) (k x) hxZ a,
      ← I.sheaf.presheaf.germ_res_apply (homOfLE hZW) (k x) hxZ t,
      ← AlgebraicGeometry.Scheme.Modules.germ_smul]
    have hr2 : V.presheaf.germ (k ⁻¹ᵁ U) x hxU (k.app U a) = 0 := by
      rw [← Scheme.Hom.germ_stalkMap_apply]
      exact hr
    obtain ⟨VV, iV, hxVV, hVV⟩ := (TopCat.Presheaf.germ_eq_zero_iff (F := V.presheaf)
      (k.app U a) hxU).mp hr2
    have hmem : (VV.carrier : Set V) ∈ Filter.comap k (nhds (k x)) := by
      rw [← (Scheme.Hom.isClosedEmbedding k).isInducing.nhds_eq_comap x]
      exact VV.isOpen.mem_nhds hxVV
    obtain ⟨tset, htset, htVV⟩ := Filter.mem_comap.mp hmem
    obtain ⟨Z0set, hZ0sub, hZ0open, hxZ0set⟩ := mem_nhds_iff.mp htset
    set Z0 : V'.Opens := ⟨Z0set, hZ0open⟩ with hZ0def
    set Z1 : V'.Opens := Z0 ⊓ Z with hZ1def
    have hxZ1 : k x ∈ Z1 := ⟨hxZ0set, hxZ⟩
    have hZ1Z : Z1 ≤ Z := inf_le_right
    have hZ1U : Z1 ≤ U := inf_le_right.trans hZU
    have hZ1W : Z1 ≤ W := inf_le_right.trans hZW
    have hle : (k ⁻¹ᵁ Z1) ≤ VV := fun y hy => htVV (hZ0sub hy.1)
    set a1 : Γ(V', Z1) := V'.presheaf.map (homOfLE hZ1U).op a with ha1def
    set t1 : Γ(I.sheaf, Z1) := I.sheaf.presheaf.map (homOfLE hZ1W).op t with ht1def
    have ha1eq : V'.presheaf.map (homOfLE hZ1Z).op (V'.presheaf.map (homOfLE hZU).op a)
        = a1 := by
      have hcomp : (homOfLE hZ1Z ≫ homOfLE hZU) = homOfLE hZ1U := Subsingleton.elim _ _
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, hcomp]
    have ht1eq : I.sheaf.presheaf.map (homOfLE hZ1Z).op
          (I.sheaf.presheaf.map (homOfLE hZW).op t) = t1 := by
      have hcomp : (homOfLE hZ1Z ≫ homOfLE hZW) = homOfLE hZ1W := Subsingleton.elim _ _
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, hcomp]
    have hfactor : V.presheaf.map ((TopologicalSpace.Opens.map k.base).map (homOfLE hZ1U)).op (k.app U a)
        = 0 := by
      have heq : ((TopologicalSpace.Opens.map k.base).map (homOfLE hZ1U)) = (homOfLE hle ≫ iV) :=
        Subsingleton.elim _ _
      rw [heq, op_comp, Functor.map_comp, ConcreteCategory.comp_apply, hVV, map_zero]
    have hak : (k.app Z1) a1 = 0 := by
      have hnat := k.naturality (homOfLE hZ1U).op
      have happ := ConcreteCategory.congr_hom hnat a
      simp only [ConcreteCategory.comp_apply] at happ
      rw [ha1def, happ]
      exact hfactor
    have ha1mem : a1 ∈ I.sections Z1 := by
      rw [← hI]
      exact (Scheme.Hom.mem_ker_sections_iff k).mpr hak
    set b1 : Γ(V', Z1) := (Scheme.Modules.Hom.app I.sheafι Z1) t1 with hb1def
    have hb1mem : b1 ∈ I.sections Z1 := I.sheafι_app_mem Z1 t1
    have hprod : a1 * b1 = 0 := by
      have hmem2 := Scheme.IdealSheafData.mul_mem_sections_mul ha1mem hb1mem
      have hII : I * I = 0 := by
        rw [← pow_two, ← hI]
        exact hsq
      rw [hII, Scheme.IdealSheafData.zero_eq_bot, Scheme.IdealSheafData.sections_bot] at hmem2
      exact Ideal.mem_bot.mp hmem2
    have h0eq : I.sectionMk (0 : Γ(V', Z1)) (zero_mem _) = 0 := by
      have hz : (Scheme.Modules.Hom.app I.sheafι Z1) (0 : Γ(I.sheaf, Z1))
          = (0 : Γ(V', Z1)) := map_zero _
      exact ((I.sectionMk_inj _ _).mpr hz).symm.trans
        (I.sectionMk_sheafι_app (0 : Γ(I.sheaf, Z1)))
    have hsection0 : I.sheaf.presheaf.map (homOfLE hZ1Z).op
          ((V'.presheaf.map (homOfLE hZU).op a) •
            (I.sheaf.presheaf.map (homOfLE hZW).op t)) = 0 := by
      rw [Scheme.Modules.map_smul, ha1eq, ht1eq]
      have ht1eq2 : t1 = I.sectionMk b1 hb1mem :=
        (I.sectionMk_sheafι_app t1).symm
      rw [ht1eq2, I.smul_sectionMk, ← h0eq, I.sectionMk_inj]
      exact hprod
    refine (TopCat.Presheaf.germ_eq_zero_iff _ hxZ).mpr ⟨Z1, homOfLE hZ1Z, hxZ1, hsection0⟩
  refine (Stacks.AlgebraicGeometry.SheafOfModules.isIso_iff_bijective_stalkMap _).mpr ?_
  intro y
  obtain ⟨x, rfl⟩ := hsurj y
  obtain ⟨e, he⟩ := squareZero_unit_stalk_bijective k I.sheaf x (hann x)
  set c : ((Scheme.Modules.pushforward k).obj
        ((Scheme.Modules.pullback k).obj I.sheaf)).presheaf.stalk (k x) ⟶
      ((Scheme.Modules.pullback k).obj I.sheaf).presheaf.stalk x :=
    TopCat.Presheaf.stalkPushforward AddCommGrpCat.{u} k.base
      (((Scheme.Modules.pullback k).obj I.sheaf).presheaf) x with hcdef
  haveI : IsIso c := TopCat.Presheaf.stalkPushforward.stalkPushforward_iso_of_isInducing
    AddCommGrpCat.{u} (Scheme.Hom.isClosedEmbedding k).isInducing _ x
  have hcomp : ∀ m : I.sheaf.presheaf.stalk (k x),
      ConcreteCategory.hom c ((Stacks.AlgebraicGeometry.SheafOfModules.stalkMap V'.ringCatSheaf
        (k x) ((Scheme.Modules.pullbackPushforwardAdjunction k).unit.app I.sheaf)).hom m)
        = e m := by
    intro m
    obtain ⟨U, hxU, s, rfl⟩ := I.sheaf.presheaf.exists_germ_eq m
    have h1 := Stacks.AlgebraicGeometry.SheafOfModules.stalkMap_germ V'.ringCatSheaf (k x)
      ((Scheme.Modules.pullbackPushforwardAdjunction k).unit.app I.sheaf) U hxU s
    have h2 := TopCat.Presheaf.stalkPushforward_germ_apply AddCommGrpCat.{u} k.base
      (((Scheme.Modules.pullback k).obj I.sheaf).presheaf) U x hxU
      ((((Scheme.Modules.pullbackPushforwardAdjunction k).unit.app I.sheaf).val.app
        (Opposite.op U)) s)
    have h3 := he U hxU s
    exact (congrArg (ConcreteCategory.hom c) h1).trans (h2.trans h3.symm)
  have hbijc : Function.Bijective (ConcreteCategory.hom c) :=
    ConcreteCategory.bijective_of_isIso c
  refine ⟨fun a b hab => e.injective ?_, fun b => ?_⟩
  · rw [← hcomp a, ← hcomp b, hab]
  · obtain ⟨a, ha⟩ := e.surjective (ConcreteCategory.hom c b)
    refine ⟨a, hbijc.injective ?_⟩
    rw [hcomp a, ha]

/-- Local equation for translating one scheme map to another by a differential map. -/
def liftPerturbation
    {V V' : Scheme.{u}} (k : V ⟶ V') (I : V'.IdealSheafData)
    (a : V ⟶ Y) (g g' : V' ⟶ Y)
    (θ : (Scheme.Modules.pullback a).obj (HodgeAtoms.schemeDifferentialPair q).1 ⟶
      (Scheme.Modules.pullback k).obj I.sheaf) : Prop :=
      ∀ (U : Y.Opens) (W : V'.Opens) (hU : k ⁻¹ᵁ W ≤ a ⁻¹ᵁ U) (x : Γ(Y, U)),
        let Ω := (HodgeAtoms.schemeDifferentialPair q).1
        let dx := ((Scheme.Modules.pullback a).obj Ω).val.map (homOfLE hU).op
          (((Scheme.Modules.pullbackPushforwardAdjunction a).unit.app Ω).app U
            ((HodgeAtoms.schemeDifferentialPair q).2.d x))
        ∃ (hg : W ≤ g ⁻¹ᵁ U) (hg' : W ≤ g' ⁻¹ᵁ U) (v : Γ(I.sheaf, W)),
          g'.appLE U W hg' x = g.appLE U W hg x + (show Γ(V', W) from I.sheafι.app W v) ∧
            ((Scheme.Modules.pullbackPushforwardAdjunction k).unit.app I.sheaf).app W v =
              θ.app (k ⁻¹ᵁ W) dx

/-- Unfold `liftPerturbation` at a target open `U`, lifted open `W`, and section `x`. -/
theorem liftPerturbation_apply
    {V V' : Scheme.{u}} {k : V ⟶ V'} {I : V'.IdealSheafData}
    {a : V ⟶ Y} {g g' : V' ⟶ Y}
    {θ : (Scheme.Modules.pullback a).obj (HodgeAtoms.schemeDifferentialPair q).1 ⟶
      (Scheme.Modules.pullback k).obj I.sheaf}
    (h : liftPerturbation q k I a g g' θ)
    (U : Y.Opens) (W : V'.Opens) (hU : k ⁻¹ᵁ W ≤ a ⁻¹ᵁ U) (x : Γ(Y, U)) :
    let Ω := (HodgeAtoms.schemeDifferentialPair q).1
    let dx := ((Scheme.Modules.pullback a).obj Ω).val.map (homOfLE hU).op
      (((Scheme.Modules.pullbackPushforwardAdjunction a).unit.app Ω).app U
        ((HodgeAtoms.schemeDifferentialPair q).2.d x))
    ∃ (hg : W ≤ g ⁻¹ᵁ U) (hg' : W ≤ g' ⁻¹ᵁ U) (v : Γ(I.sheaf, W)),
      g'.appLE U W hg' x = g.appLE U W hg x + (show Γ(V', W) from I.sheafι.app W v) ∧
        ((Scheme.Modules.pullbackPushforwardAdjunction k).unit.app I.sheaf).app W v =
          θ.app (k ⁻¹ᵁ W) dx :=
  h U W hU x

/-- Adding the relative derivation determined by a map to the conormal
sheaf produces a scheme lift over the same base. -/
theorem squareZeroSchemeLift_translate
    {V V' : Scheme.{u}} (k : V ⟶ V') (hk : IsSquareZeroThickening k)
    (I : V'.IdealSheafData) (hI : k.ker = I)
    (a : V ⟶ Y) (g : V' ⟶ Y) (restricts : k ≫ g = a)
    (θ : (Scheme.Modules.pullback a).obj (HodgeAtoms.schemeDifferentialPair q).1 ⟶
      (Scheme.Modules.pullback k).obj I.sheaf) :
    ∃ g' : V' ⟶ Y, k ≫ g' = a ∧ g' ≫ q = g ≫ q ∧
      liftPerturbation q k I a g g' θ := by
  subst restricts
  haveI : IsClosedImmersion k := hk.1
  have hsq : k.ker ^ 2 = 0 := hk.2
  haveI : IsIso ((Scheme.Modules.pullbackPushforwardAdjunction k).unit.app I.sheaf) :=
    squareZero_unit_isIso k hk I hI
  let Ω := (HodgeAtoms.schemeDifferentialPair q).1
  let d := (HodgeAtoms.schemeDifferentialPair q).2
  let J := (Scheme.Modules.pullback k).obj I.sheaf
  let η := (Scheme.Modules.pullbackPushforwardAdjunction k).unit.app I.sheaf
  haveI : IsIso η := squareZero_unit_isIso k hk I hI
  let φ := (Scheme.Modules.pullbackPushforwardAdjunction (k ≫ g)).homEquiv Ω J θ
  let F : Ω ⟶ (Scheme.Modules.pushforward g).obj I.sheaf :=
    φ ≫ (Scheme.Modules.pushforwardComp k g).inv.app J ≫
      (Scheme.Modules.pushforward g).map (inv η)
  have hmul0 : ∀ {W : V'.Opens} {s t : Γ(V', W)}, s ∈ I.sections W → t ∈ I.sections W →
      s * t = 0 := by
    intro W s t hs ht
    have hmem2 := Scheme.IdealSheafData.mul_mem_sections_mul hs ht
    have hII : I * I = 0 := by
      rw [← pow_two, ← hI]
      exact hsq
    rw [hII, Scheme.IdealSheafData.zero_eq_bot, Scheme.IdealSheafData.sections_bot] at hmem2
    exact Ideal.mem_bot.mp hmem2
  set αq := ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u} q.base).homEquiv
    B.sheaf Y.sheaf).symm ⟨q.c⟩ with hαqdef
  have hunW : ∀ (W : B.Opens) (t : Γ(B, W)), d.d ((q.app W).hom t) = 0 := by
    intro W t
    have hhom := (TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u} q.base).homEquiv_unit
      (X := B.sheaf) (Y := Y.sheaf) αq
    rw [hαqdef, Equiv.apply_symm_apply] at hhom
    have h2 := congrArg (fun f => f.hom.app (op W) t) hhom
    have hunit : αq.hom.app (op (q ⁻¹ᵁ W))
        (((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u} q.base).unit.app
          B.sheaf).hom.app (op W) t) = (q.app W).hom t := h2.symm
    rw [← hunit]
    exact d.d_app _
  let P : Stacks.Thickenings.SquareZeroPerturbation g :=
    { value := fun U x => I.sheafι.app (g ⁻¹ᵁ U) (Scheme.Modules.Hom.app F U (d.d x))
      value_zero := fun U => by
        have h2 : Scheme.Modules.Hom.app I.sheafι (g ⁻¹ᵁ U)
            (Scheme.Modules.Hom.app F U (d.d (0 : Γ(Y, U)))) = 0 :=
          (congrArg (Scheme.Modules.Hom.app I.sheafι (g ⁻¹ᵁ U))
            ((congrArg (Scheme.Modules.Hom.app F U) (map_zero d.d)).trans
              (map_zero _))).trans (map_zero _)
        exact h2
      value_one := fun U => by
        have hd1 : d.d (1 : Γ(Y, U)) = 0 :=
          PresheafOfModulesOfCommRing.Derivation.d_one d (op U)
        have h2 : Scheme.Modules.Hom.app I.sheafι (g ⁻¹ᵁ U)
            (Scheme.Modules.Hom.app F U (d.d (1 : Γ(Y, U)))) = 0 :=
          (congrArg (Scheme.Modules.Hom.app I.sheafι (g ⁻¹ᵁ U))
            ((congrArg (Scheme.Modules.Hom.app F U) hd1).trans (map_zero _))).trans
            (map_zero _)
        exact h2
      value_add := fun U s t => by
        have h1 : (Scheme.Modules.Hom.app F U).hom (d.d (s + t)) =
            (Scheme.Modules.Hom.app F U).hom (d.d s) + (Scheme.Modules.Hom.app F U).hom (d.d t) :=
          (congrArg (Scheme.Modules.Hom.app F U).hom (map_add d.d s t)).trans (map_add _ _ _)
        have h2 : (Scheme.Modules.Hom.app I.sheafι (g ⁻¹ᵁ U)).hom
              ((Scheme.Modules.Hom.app F U).hom (d.d (s + t))) =
            ((Scheme.Modules.Hom.app I.sheafι (g ⁻¹ᵁ U)).hom
              ((Scheme.Modules.Hom.app F U).hom (d.d s)) : Γ(V', g ⁻¹ᵁ U)) +
              ((Scheme.Modules.Hom.app I.sheafι (g ⁻¹ᵁ U)).hom
                ((Scheme.Modules.Hom.app F U).hom (d.d t)) : Γ(V', g ⁻¹ᵁ U)) :=
          (congrArg (Scheme.Modules.Hom.app I.sheafι (g ⁻¹ᵁ U)).hom h1).trans (map_add _ _ _)
        exact h2
      value_leibniz := fun U s t => by
        have stepF : Scheme.Modules.Hom.app F U (d.d (s * t)) =
            s • Scheme.Modules.Hom.app F U (d.d t) + t • Scheme.Modules.Hom.app F U (d.d s) :=
          (congrArg (Scheme.Modules.Hom.app F U) (d.d_mul s t)).trans
            ((map_add _ _ _).trans (congrArg₂ (· + ·)
              (Scheme.Modules.Hom.app_smul F s (d.d t))
              (Scheme.Modules.Hom.app_smul F t (d.d s))))
        have stepι : Scheme.Modules.Hom.app I.sheafι (g ⁻¹ᵁ U)
              (Scheme.Modules.Hom.app F U (d.d (s * t))) =
            (g.app U).hom s • (show Γ(V', g ⁻¹ᵁ U) from
                Scheme.Modules.Hom.app I.sheafι (g ⁻¹ᵁ U) (Scheme.Modules.Hom.app F U (d.d t))) +
              (g.app U).hom t • (show Γ(V', g ⁻¹ᵁ U) from
                Scheme.Modules.Hom.app I.sheafι (g ⁻¹ᵁ U) (Scheme.Modules.Hom.app F U (d.d s))) :=
          (congrArg (Scheme.Modules.Hom.app I.sheafι (g ⁻¹ᵁ U)) stepF).trans
            ((map_add _ _ _).trans (congrArg₂ (· + ·)
              ((congrArg (Scheme.Modules.Hom.app I.sheafι (g ⁻¹ᵁ U))
                (TauCeti.AlgebraicGeometry.pushforward_obj_smul g I.sheaf s
                  (Scheme.Modules.Hom.app F U (d.d t)))).trans
                (Scheme.Modules.Hom.app_smul I.sheafι ((g.app U).hom s)
                  (show Γ(I.sheaf, g ⁻¹ᵁ U) from Scheme.Modules.Hom.app F U (d.d t))))
              ((congrArg (Scheme.Modules.Hom.app I.sheafι (g ⁻¹ᵁ U))
                (TauCeti.AlgebraicGeometry.pushforward_obj_smul g I.sheaf t
                  (Scheme.Modules.Hom.app F U (d.d s)))).trans
                (Scheme.Modules.Hom.app_smul I.sheafι ((g.app U).hom t)
                  (show Γ(I.sheaf, g ⁻¹ᵁ U) from Scheme.Modules.Hom.app F U (d.d s))))))
        exact stepι
      value_mul_value := fun U s t =>
        hmul0 (I.sheafι_app_mem _ _) (I.sheafι_app_mem _ _)
      value_naturality := fun {V W} hWV s => by
        have step1 : Scheme.Modules.Hom.app F W (d.d ((Y.presheaf.map (homOfLE hWV).op) s)) =
            I.sheaf.presheaf.map (homOfLE (g.preimage_mono hWV)).op
              (Scheme.Modules.Hom.app F V (d.d s)) :=
          (congrArg (Scheme.Modules.Hom.app F W) (d.d_map (homOfLE hWV).op s)).trans
            (PresheafOfModules.naturality_apply F.val (homOfLE hWV).op (d.d s))
        exact (congrArg (fun z => (Scheme.Modules.Hom.app I.sheafι (g ⁻¹ᵁ W) z :
          Γ(V', g ⁻¹ᵁ W))) step1).trans (I.sheafι_app_map _ _) }
  refine ⟨P.perturb, ?_, ?_, ?_⟩
  · refine Scheme.Hom.ext rfl (fun V ↦ CommRingCat.hom_ext (RingHom.ext fun s ↦ ?_))
    refine (CommRingCat.comp_apply _ _ s).trans
      ((Stacks.Thickenings.presheaf_map_self _ _).trans ?_)
    have hmem : P.value V s ∈ k.ker.sections (g ⁻¹ᵁ V) := by
      rw [hI]
      exact I.sheafι_app_mem _ _
    have h0 : (k.app (g ⁻¹ᵁ V)).hom (P.value V s) = 0 :=
      (Scheme.Hom.mem_ker_sections_iff k).mp hmem
    have step1 : (k.app (g ⁻¹ᵁ V)).hom ((P.perturb.app V).hom s) =
        (k.app (g ⁻¹ᵁ V)).hom ((g.app V).hom s + P.value V s) :=
      congrArg (k.app (g ⁻¹ᵁ V)).hom (P.perturb_app V s)
    have step2 : (k.app (g ⁻¹ᵁ V)).hom ((g.app V).hom s + P.value V s) =
        (k.app (g ⁻¹ᵁ V)).hom ((g.app V).hom s) := by
      rw [map_add, h0, add_zero]
    exact step1.trans step2
  · refine Scheme.Hom.ext rfl (fun W ↦ CommRingCat.hom_ext (RingHom.ext fun t ↦ ?_))
    refine (CommRingCat.comp_apply _ _ t).trans
      ((Stacks.Thickenings.presheaf_map_self _ _).trans ?_)
    have hval0 : P.value (q ⁻¹ᵁ W) ((q.app W).hom t) = 0 := by
      have h1 : (Scheme.Modules.Hom.app F (q ⁻¹ᵁ W)).hom (d.d ((q.app W).hom t)) = 0 := by
        rw [hunW W t]
        exact map_zero _
      have h2 : (Scheme.Modules.Hom.app I.sheafι (g ⁻¹ᵁ (q ⁻¹ᵁ W))).hom
          ((Scheme.Modules.Hom.app F (q ⁻¹ᵁ W)).hom (d.d ((q.app W).hom t))) = 0 := by
        rw [h1]
        exact map_zero _
      exact h2
    have step1 : (P.perturb.app (q ⁻¹ᵁ W)).hom ((q.app W).hom t) =
        (g.app (q ⁻¹ᵁ W)).hom ((q.app W).hom t) +
          P.value (q ⁻¹ᵁ W) ((q.app W).hom t) :=
      P.perturb_app (q ⁻¹ᵁ W) ((q.app W).hom t)
    have step2 : (g.app (q ⁻¹ᵁ W)).hom ((q.app W).hom t) +
          P.value (q ⁻¹ᵁ W) ((q.app W).hom t) =
        (g.app (q ⁻¹ᵁ W)).hom ((q.app W).hom t) := by
      rw [hval0, add_zero]
    exact step1.trans step2
  · intro U W hU x
    have hnil : IsNilpotent k.ker := ⟨2, hsq⟩
    haveI : TauCeti.AlgebraicGeometry.IsThickening k :=
      TauCeti.AlgebraicGeometry.isThickening_of_isNilpotent_ker k hnil
    have hsurj : Function.Surjective k := Surjective.surj
    have hg : W ≤ g ⁻¹ᵁ U := by
      intro y hy
      obtain ⟨x, rfl⟩ := hsurj y
      exact hU hy
    refine ⟨hg, by rw [P.perturb_preimage]; exact hg,
      I.sheaf.presheaf.map (homOfLE hg).op (Scheme.Modules.Hom.app F U (d.d x)), ?_, ?_⟩
    · rw [Scheme.Hom.appLE, Scheme.Hom.appLE, CommRingCat.comp_apply,
        CommRingCat.comp_apply, P.perturb_app]
      show (V'.presheaf.map (homOfLE hg).op).hom ((g.app U).hom x + P.value U x) =
        (V'.presheaf.map (homOfLE hg).op).hom ((g.app U).hom x) +
          (show Γ(V', W) from Scheme.Modules.Hom.app I.sheafι W
            (I.sheaf.presheaf.map (homOfLE hg).op (Scheme.Modules.Hom.app F U (d.d x))))
      rw [map_add]
      congr 1
      show (V'.presheaf.map (homOfLE hg).op).hom (P.value U x) = _
      show (V'.presheaf.map (homOfLE hg).op).hom
          (Scheme.Modules.Hom.app I.sheafι (g ⁻¹ᵁ U)
            (Scheme.Modules.Hom.app F U (d.d x)) : Γ(V', g ⁻¹ᵁ U)) = _
      exact (I.sheafι_app_map (homOfLE hg) _).symm
    · have hA : Scheme.Modules.Hom.app η (g ⁻¹ᵁ U) (Scheme.Modules.Hom.app F U (d.d x)) =
          Scheme.Modules.Hom.app φ U (d.d x) := by
        have hF : Scheme.Modules.Hom.app F U (d.d x) =
            Scheme.Modules.Hom.app (inv η) (g ⁻¹ᵁ U) (Scheme.Modules.Hom.app φ U (d.d x)) := by
          have hF1 : Scheme.Modules.Hom.app F U (d.d x) =
              Scheme.Modules.Hom.app ((Scheme.Modules.pushforward g).map (inv η)) U
                (Scheme.Modules.Hom.app ((Scheme.Modules.pushforwardComp k g).inv.app J) U
                  (Scheme.Modules.Hom.app φ U (d.d x))) := rfl
          have hF2 : Scheme.Modules.Hom.app ((Scheme.Modules.pushforward g).map (inv η)) U
                (Scheme.Modules.Hom.app ((Scheme.Modules.pushforwardComp k g).inv.app J) U
                  (Scheme.Modules.Hom.app φ U (d.d x))) =
              Scheme.Modules.Hom.app (inv η) (g ⁻¹ᵁ U)
                (Scheme.Modules.Hom.app ((Scheme.Modules.pushforwardComp k g).inv.app J) U
                  (Scheme.Modules.Hom.app φ U (d.d x))) :=
            congrArg (fun ψ : Γ((Scheme.Modules.pushforward g).obj
                ((Scheme.Modules.pushforward k).obj J), U) ⟶ Γ(I.sheaf, g ⁻¹ᵁ U) =>
              ConcreteCategory.hom ψ (Scheme.Modules.Hom.app
                ((Scheme.Modules.pushforwardComp k g).inv.app J) U
                  (Scheme.Modules.Hom.app φ U (d.d x))))
              (Scheme.Modules.pushforward_map_app g (inv η) U)
          have hF3 : Scheme.Modules.Hom.app ((Scheme.Modules.pushforwardComp k g).inv.app J) U
                (Scheme.Modules.Hom.app φ U (d.d x)) =
              Scheme.Modules.Hom.app φ U (d.d x) :=
            congrArg (fun ψ : Γ((Scheme.Modules.pushforward (k ≫ g)).obj J, U) ⟶
                Γ((Scheme.Modules.pushforward k ⋙ Scheme.Modules.pushforward g).obj J, U) =>
              ConcreteCategory.hom ψ (Scheme.Modules.Hom.app φ U (d.d x)))
              (Scheme.Modules.pushforwardComp_inv_app_app k g U)
          exact (hF1.trans hF2).trans
            (congrArg (fun z => Scheme.Modules.Hom.app (inv η) (g ⁻¹ᵁ U) z) hF3)
        have hA1 : Scheme.Modules.Hom.app η (g ⁻¹ᵁ U) (Scheme.Modules.Hom.app F U (d.d x)) =
            Scheme.Modules.Hom.app η (g ⁻¹ᵁ U)
              (Scheme.Modules.Hom.app (inv η) (g ⁻¹ᵁ U) (Scheme.Modules.Hom.app φ U (d.d x))) :=
          congrArg (Scheme.Modules.Hom.app η (g ⁻¹ᵁ U)) hF
        have hA2 : Scheme.Modules.Hom.app η (g ⁻¹ᵁ U)
              (Scheme.Modules.Hom.app (inv η) (g ⁻¹ᵁ U) (Scheme.Modules.Hom.app φ U (d.d x))) =
            Scheme.Modules.Hom.app (inv η ≫ η) (g ⁻¹ᵁ U) (Scheme.Modules.Hom.app φ U (d.d x)) :=
          rfl
        have hA3 : Scheme.Modules.Hom.app (inv η ≫ η) (g ⁻¹ᵁ U)
              (Scheme.Modules.Hom.app φ U (d.d x)) =
            Scheme.Modules.Hom.app φ U (d.d x) := by
          rw [IsIso.inv_hom_id]
          rfl
        exact (hA1.trans hA2).trans hA3
      have hB : Scheme.Modules.Hom.app θ ((k ≫ g) ⁻¹ᵁ U)
            (Scheme.Modules.Hom.app
              ((Scheme.Modules.pullbackPushforwardAdjunction (k ≫ g)).unit.app Ω) U (d.d x)) =
          Scheme.Modules.Hom.app φ U (d.d x) := by
        have hB1 : Scheme.Modules.Hom.app θ ((k ≫ g) ⁻¹ᵁ U)
              (Scheme.Modules.Hom.app
                ((Scheme.Modules.pullbackPushforwardAdjunction (k ≫ g)).unit.app Ω) U (d.d x)) =
            Scheme.Modules.Hom.app ((Scheme.Modules.pushforward (k ≫ g)).map θ) U
              (Scheme.Modules.Hom.app
                ((Scheme.Modules.pullbackPushforwardAdjunction (k ≫ g)).unit.app Ω) U (d.d x)) :=
          (congrArg (fun ψ : Γ((Scheme.Modules.pushforward (k ≫ g)).obj
                ((Scheme.Modules.pullback (k ≫ g)).obj Ω), U) ⟶ Γ(J, (k ≫ g) ⁻¹ᵁ U) =>
              ConcreteCategory.hom ψ (Scheme.Modules.Hom.app
                ((Scheme.Modules.pullbackPushforwardAdjunction (k ≫ g)).unit.app Ω) U (d.d x)))
            (Scheme.Modules.pushforward_map_app (k ≫ g) θ U)).symm
        have hB2 : Scheme.Modules.Hom.app ((Scheme.Modules.pushforward (k ≫ g)).map θ) U
              (Scheme.Modules.Hom.app
                ((Scheme.Modules.pullbackPushforwardAdjunction (k ≫ g)).unit.app Ω) U (d.d x)) =
            Scheme.Modules.Hom.app
              ((Scheme.Modules.pullbackPushforwardAdjunction (k ≫ g)).unit.app Ω ≫
                (Scheme.Modules.pushforward (k ≫ g)).map θ) U (d.d x) := rfl
        have hB3 : Scheme.Modules.Hom.app
              ((Scheme.Modules.pullbackPushforwardAdjunction (k ≫ g)).unit.app Ω ≫
                (Scheme.Modules.pushforward (k ≫ g)).map θ) U (d.d x) =
            Scheme.Modules.Hom.app φ U (d.d x) :=
          (congrArg (fun ψ : Ω ⟶ (Scheme.Modules.pushforward (k ≫ g)).obj J =>
            Scheme.Modules.Hom.app ψ U (d.d x))
            ((Scheme.Modules.pullbackPushforwardAdjunction (k ≫ g)).homEquiv_unit
              (X := Ω) (Y := J) (f := θ))).symm
        exact (hB1.trans hB2).trans hB3
      have step1 : Scheme.Modules.Hom.app η W (I.sheaf.presheaf.map (homOfLE hg).op
            (Scheme.Modules.Hom.app F U (d.d x))) =
          ((Scheme.Modules.pushforward k).obj J).presheaf.map (homOfLE hg).op
            (Scheme.Modules.Hom.app η (g ⁻¹ᵁ U) (Scheme.Modules.Hom.app F U (d.d x))) :=
        PresheafOfModules.naturality_apply η.val (homOfLE hg).op _
      have step2 : ((Scheme.Modules.pushforward k).obj J).presheaf.map (homOfLE hg).op
            (Scheme.Modules.Hom.app η (g ⁻¹ᵁ U) (Scheme.Modules.Hom.app F U (d.d x))) =
          J.presheaf.map ((TopologicalSpace.Opens.map k.base).map (homOfLE hg)).op
            (Scheme.Modules.Hom.app φ U (d.d x)) := by
        rw [Scheme.Modules.pushforward_obj_presheaf_map, hA]
        rfl
      have step3 : J.presheaf.map ((TopologicalSpace.Opens.map k.base).map (homOfLE hg)).op
            (Scheme.Modules.Hom.app φ U (d.d x)) =
          J.presheaf.map (homOfLE hU).op
            (Scheme.Modules.Hom.app θ ((k ≫ g) ⁻¹ᵁ U)
              (Scheme.Modules.Hom.app
                ((Scheme.Modules.pullbackPushforwardAdjunction (k ≫ g)).unit.app Ω) U (d.d x))) := by
        rw [show ((TopologicalSpace.Opens.map k.base).map (homOfLE hg)).op = (homOfLE hU).op from
          Subsingleton.elim _ _, hB]
        rfl
      have step4 : J.presheaf.map (homOfLE hU).op
            (Scheme.Modules.Hom.app θ ((k ≫ g) ⁻¹ᵁ U)
              (Scheme.Modules.Hom.app
                ((Scheme.Modules.pullbackPushforwardAdjunction (k ≫ g)).unit.app Ω) U (d.d x))) =
          Scheme.Modules.Hom.app θ (k ⁻¹ᵁ W)
            (((Scheme.Modules.pullback (k ≫ g)).obj Ω).val.map (homOfLE hU).op
              (Scheme.Modules.Hom.app
                ((Scheme.Modules.pullbackPushforwardAdjunction (k ≫ g)).unit.app Ω) U (d.d x))) :=
        (PresheafOfModules.naturality_apply θ.val (homOfLE hU).op _).symm
      exact ((step1.trans step2).trans step3).trans step4

open Scheme.Modules in
/-- Read a lift derivation, using a fixed lift for the module structure, as a
relative derivation into the pushforward of the ideal. -/
private theorem liftDerivation_onIdeal
    {V V' : Scheme.{u}} (k : V ⟶ V') [IsClosedImmersion k] (I : V'.IdealSheafData) (hI : k.ker = I)
    (g : V' ⟶ Y) (D : LiftDerivation k (k ≫ g) q) :
    ∃ F : (HodgeAtoms.schemeDifferentialPair q).1 ⟶ (pushforward g).obj I.sheaf,
      ∀ (U : Y.Opens) (x : Γ(Y, U)),
        I.sheafι.app (g ⁻¹ᵁ U) (Scheme.Modules.Hom.app F U ((HodgeAtoms.schemeDifferentialPair q).2.d x)) =
          D.val U ⟨g ⁻¹ᵁ U, le_rfl⟩ x := by
  let M := (pushforward g).obj I.sheaf
  have hD := D.isLiftDerivation
  let d (U : Y.Opens) (x : Γ(Y, U)) : Γ(M, U) :=
    I.sectionMk (D.val U ⟨g ⁻¹ᵁ U, le_rfl⟩ x) (by
      rw [← hI, Scheme.Hom.mem_ker_sections_iff]
      exact hD.app_apply_eq_zero _ _ _ _)
  have hd (U : Y.Opens) (x : Γ(Y, U)) :
      I.sheafι.app (g ⁻¹ᵁ U) (d U x) = D.val U ⟨g ⁻¹ᵁ U, le_rfl⟩ x :=
    I.sheafι_app_sectionMk _ _
  let δ (U : Y.Opens) : Γ(Y, U) →+ Γ(M, U) :=
    AddMonoidHom.mk' (d U) (by
      intro x y
      apply I.sheafι_app_injective (g ⁻¹ᵁ U)
      exact ((hd U _).trans (hD.map_add _ _ _ x y)).trans
        ((congrArg₂ (· + ·) (hd U x).symm (hd U y).symm).trans (map_add _ _ _).symm))
  have hone (U : Y.Opens) : δ U 1 = 0 := by
    apply I.sheafι_app_injective (g ⁻¹ᵁ U)
    exact ((hd U 1).trans (D.map_one_eq_zero U _)).trans (map_zero _).symm
  let Δ : PresheafOfModulesOfCommRing.Derivation' M.val
      (Stacks.AlgebraicGeometry.SheafOfModules.constIntMap Y.presheaf) :=
    { d := fun {U} => δ U.unop
      d_mul := by
        intro U x y
        let Z := U.unop
        let s : Γ(Y, Z) := x
        let t : Γ(Y, Z) := y
        let ι := I.sheafι.app (g ⁻¹ᵁ Z)
        have aux (r : Γ(Y, Z)) (w : Γ(Y, Z)) :
            ι (r • d Z w) = (g.app Z r) * D.val Z ⟨g ⁻¹ᵁ Z, le_rfl⟩ w := by
          refine (congrArg ι (pushforward_obj_smul g I.sheaf r (d Z w))).trans ?_
          refine (Scheme.Modules.Hom.app_smul I.sheafι (g.app Z r)
            (show Γ(I.sheaf, g ⁻¹ᵁ Z) from d Z w)).trans ?_
          exact congrArg (fun m : Γ(V', g ⁻¹ᵁ Z) => g.app Z r * m) (hd Z w)
        have red (r : Γ(Y, Z)) : k.app _ (g.app Z r) = (k ≫ g).appLE Z _ le_rfl r := by
          rw [← g.appLE_eq_app]
          exact app_appLE_of_comp_eq (i := k) (b := g) rfl _ _ _
        apply I.sheafι_app_injective (g ⁻¹ᵁ Z)
        exact ((hd Z _).trans (hD.leibniz Z _ _ s t _ _ (red s) (red t))).trans
          ((congrArg₂ (· + ·) (aux s t).symm (aux t s).symm).trans (map_add _ _ _).symm)
      d_map := by
        intro U W r x
        change d W.unop (Y.presheaf.map r x) =
          ((pushforward g).obj I.sheaf).presheaf.map r.unop.op (d U.unop x)
        rw [pushforward_obj_presheaf_map]
        apply I.sheafι_app_injective (g ⁻¹ᵁ W.unop)
        exact ((hd W.unop _).trans (hD.apply_map _ _ r.unop.le (g.preimage_mono r.unop.le) x)).trans
          ((congrArg (V'.presheaf.map (homOfLE (g.preimage_mono r.unop.le)).op)
            (hd U.unop x).symm).trans (I.sheafι_app_map _ _).symm)
      d_app := fun {U} x =>
        Stacks.AlgebraicGeometry.SheafOfModules.constIntMap_app_eq_zero
          (P := Y.presheaf) (δ U.unop) (hone U.unop) x }
  have hbase (W : B.Opens) (x : Γ(B, W)) : Δ.d ((q.app W).hom x) = 0 := by
    apply I.sheafι_app_injective (g ⁻¹ᵁ (q ⁻¹ᵁ W))
    refine (hd (q ⁻¹ᵁ W) ((q.app W).hom x)).trans (Eq.trans ?_ (map_zero _).symm)
    exact (congrArg (D.val _ _) (congrArg (fun m => m x) (q.appLE_eq_app (U := W)).symm)).trans
      (hD.map_appLE W _ _ _ le_rfl x)
  let α := Stacks.AlgebraicGeometry.inverseImageStructureMap q
  obtain ⟨F, hF⟩ := (HodgeAtoms.sheafDifferentialPair_universal α M).2
    (Stacks.AlgebraicGeometry.SheafOfModules.ofComorphism q (M := M) Δ hbase)
  refine ⟨F, fun U x => ?_⟩
  have he : Scheme.Modules.Hom.app F U ((HodgeAtoms.schemeDifferentialPair q).2.d x) = d U x :=
    PresheafOfModulesOfCommRing.Derivation.congr_d hF x
  exact (congrArg (I.sheafι.app _) he).trans (hd U x)

open Scheme.Modules in
/-- Each pair of scheme lifts determines a unique map on pulled-back
differentials, tested over the full preimage of each target open. -/
private theorem squareZeroLiftDifference
    {V V' : Scheme.{u}} (k : V ⟶ V') (hk : IsSquareZeroThickening k)
    (I : V'.IdealSheafData) (hI : k.ker = I)
    (a : V ⟶ Y) (g t : V' ⟶ Y) (hg : k ≫ g = a) (ht : k ≫ t = a)
    (hover : t ≫ q = g ≫ q) :
    let Ω : Y.Modules := (HodgeAtoms.schemeDifferentialPair q).1
    ∃! θ : (Scheme.Modules.pullback a).obj Ω ⟶ (Scheme.Modules.pullback k).obj I.sheaf,
      ∀ (U : Y.Opens) (x : Γ(Y, U)),
        let W := g ⁻¹ᵁ U
        let h := preimage_preimage_le_of_comp_eq hg U
        let dx := ((Scheme.Modules.pullback a).obj Ω).val.map (homOfLE h).op
          (((pullbackPushforwardAdjunction a).unit.app Ω).app U
            ((HodgeAtoms.schemeDifferentialPair q).2.d x))
        ∃ (e : W ≤ t ⁻¹ᵁ U) (v : Γ(I.sheaf, W)),
          t.appLE U W e x = g.app U x + (show Γ(V', W) from I.sheafι.app W v) ∧
          ((pullbackPushforwardAdjunction k).unit.app I.sheaf).app W v =
            θ.app (k ⁻¹ᵁ W) dx := by
  subst a
  intro Ω
  have : IsFirstOrderThickening k :=
    (isFirstOrderThickening_iff k).mpr ⟨hk.1, by rw [← pow_two, hk.2, Scheme.IdealSheafData.zero_eq_bot]⟩
  let b : ThickeningLift k (k ≫ g) q (g ≫ q) := ⟨g, rfl, rfl⟩
  let b' : ThickeningLift k (k ≫ g) q (g ≫ q) := ⟨t, ht, hover⟩
  let D : LiftDerivation k (k ≫ g) q := b' -ᵥ b
  obtain ⟨F, hF⟩ := liftDerivation_onIdeal q k I hI g D
  let J := (Scheme.Modules.pullback k).obj I.sheaf
  let η := (pullbackPushforwardAdjunction k).unit.app I.sheaf
  let φ : Ω ⟶ (pushforward (k ≫ g)).obj J :=
    F ≫ (pushforward g).map η ≫ (pushforwardComp k g).hom.app J
  let E := (pullbackPushforwardAdjunction (k ≫ g)).homEquiv Ω J
  let θ := E.symm φ
  let d := (HodgeAtoms.schemeDifferentialPair q).2
  have hv (U : Y.Opens) (x : Γ(Y, U)) (e : g ⁻¹ᵁ U ≤ t ⁻¹ᵁ U) :
      t.appLE U _ e x = g.app U x +
        (show Γ(V', g ⁻¹ᵁ U) from I.sheafι.app _ (Scheme.Modules.Hom.app F U (d.d x))) := by
    have h := ThickeningLift.coe_vsub_apply b' b U ⟨g ⁻¹ᵁ U, le_rfl⟩ x
    change D.val U ⟨g ⁻¹ᵁ U, le_rfl⟩ x = t.appLE U _ e x - g.appLE U (g ⁻¹ᵁ U) le_rfl x at h
    rw [Scheme.Hom.appLE_eq_app] at h
    exact (sub_eq_iff_eq_add'.mp (h.symm.trans (hF U x).symm))
  have hdx (U : Y.Opens) (x : Γ(Y, U)) :
      ((Scheme.Modules.pullback (k ≫ g)).obj Ω).val.map
          (homOfLE (preimage_preimage_le_of_comp_eq (i := k) (b := g) rfl U)).op
          (((pullbackPushforwardAdjunction (k ≫ g)).unit.app Ω).app U (d.d x)) =
        (k ≫ g).pullbackSections Ω U (d.d x) := by
    let z := d.d x
    let R := (k ≫ g) ⁻¹ᵁ U
    let res := ((Scheme.Modules.pullback (k ≫ g)).obj Ω).presheaf.map (homOfLE (le_refl R)).op
    exact (congrArg res ((k ≫ g).pullbackSections_apply Ω U z).symm).trans
      (((k ≫ g).pullbackSectionsLE_apply Ω U R le_rfl z).symm.trans
        ((k ≫ g).pullbackSectionsLE_self Ω U z))
  have hφ (U : Y.Opens) (x : Γ(Y, U)) :
      η.app (g ⁻¹ᵁ U) (Scheme.Modules.Hom.app F U (d.d x)) = Scheme.Modules.Hom.app φ U (d.d x) := by
    let T := (pushforward g).map η ≫ (pushforwardComp k g).hom.app J
    have hT : T.app U = η.app (g ⁻¹ᵁ U) := by
      dsimp only [T]
      rw [Scheme.Modules.Hom.comp_app, pushforward_map_app, pushforwardComp_hom_app_app]
      exact Category.comp_id (η.app (g ⁻¹ᵁ U))
    exact ((congrArg (fun m => m (d.d x))
      (Scheme.Modules.Hom.comp_app (U := U) F T)).trans
        ((ConcreteCategory.comp_apply (Scheme.Modules.Hom.app F U) (T.app U) (d.d x)).trans
          (congrArg (fun m => m (Scheme.Modules.Hom.app F U (d.d x))) hT))).symm
  refine ⟨θ, ?_, ?_⟩
  · intro U x W h dx
    have e : W ≤ t ⁻¹ᵁ U := le_preimage_of_preimage_le_of_comp_eq ht h
    refine ⟨e, Scheme.Modules.Hom.app F U (d.d x), hv U x e, (hφ U x).trans ?_⟩
    have hE : φ = E θ := (E.apply_symm_apply φ).symm
    exact (congrArg (fun m : Ω ⟶ (pushforward (k ≫ g)).obj J => Scheme.Modules.Hom.app m U (d.d x)) hE).trans
      ((pullbackPushforwardAdjunction_homEquiv_app_apply _ θ U _).trans (congrArg (θ.app _) (hdx U x).symm))
  · intro ψ hψ
    apply E.injective
    rw [show E θ = φ from E.apply_symm_apply φ]
    apply (HodgeAtoms.sheafDifferentialPair_universal
      (Stacks.AlgebraicGeometry.inverseImageStructureMap q) ((pushforward (k ≫ g)).obj J)).1
    apply PresheafOfModulesOfCommRing.Derivation.ext
    funext U
    apply AddMonoidHom.ext
    intro x
    obtain ⟨e, v, he, hunit⟩ := hψ U.unop x
    have hev : v = Scheme.Modules.Hom.app F U.unop (d.d x) :=
      I.sheafι_app_injective _ (add_left_cancel (G := Γ(V', g ⁻¹ᵁ U.unop)) (he.symm.trans (hv U.unop x e)))
    change (E ψ).app U.unop (d.d x) = Scheme.Modules.Hom.app φ U.unop (d.d x)
    exact (pullbackPushforwardAdjunction_homEquiv_app_apply _ ψ _ _).trans
      ((congrArg (ψ.app _) (hdx U.unop x).symm).trans (hunit.symm.trans
        ((congrArg (η.app _) hev).trans (hφ U.unop x))))

open Scheme.Modules in
/-- A fixed increment on the inverse images of all target opens
determines at most one translate. -/
private theorem liftTranslate_unique
    {V V' : Scheme.{u}} (k : V ⟶ V') (hk : IsSquareZeroThickening k)
    (I : V'.IdealSheafData) (hI : k.ker = I)
    (a : V ⟶ Y) (g t r : V' ⟶ Y) (hg : k ≫ g = a) (ht : k ≫ t = a) (hr : k ≫ r = a)
    (δ : ∀ U : Y.Opens, Γ(Y, U) → Γ((Scheme.Modules.pullback k).obj I.sheaf, k ⁻¹ᵁ (g ⁻¹ᵁ U)))
    (h : ∀ (U : Y.Opens) (x : Γ(Y, U)),
      let W := g ⁻¹ᵁ U
      ∃ (e : W ≤ t ⁻¹ᵁ U) (v : Γ(I.sheaf, W)),
        t.appLE U W e x = g.app U x + (show Γ(V', W) from I.sheafι.app W v) ∧
        ((pullbackPushforwardAdjunction k).unit.app I.sheaf).app W v = δ U x)
    (h' : ∀ (U : Y.Opens) (x : Γ(Y, U)),
      let W := g ⁻¹ᵁ U
      ∃ (e : W ≤ r ⁻¹ᵁ U) (v : Γ(I.sheaf, W)),
        r.appLE U W e x = g.app U x + (show Γ(V', W) from I.sheafι.app W v) ∧
        ((pullbackPushforwardAdjunction k).unit.app I.sheaf).app W v = δ U x) : t = r := by
  have : IsFirstOrderThickening k :=
    (isFirstOrderThickening_iff k).mpr ⟨hk.1, by rw [← pow_two, hk.2, Scheme.IdealSheafData.zero_eq_bot]⟩
  have hbase : t.base = r.base := by
    ext y
    obtain ⟨z, rfl⟩ := k.surjective y
    exact congrArg (fun m : V ⟶ Y => m (z : V)) (ht.trans hr.symm)
  refine Scheme.Hom.ext_of_appLE_eq_appLE hbase ?_
  intro U W e e' x
  have he := le_preimage_of_preimage_le_of_comp_eq hg
    ((k.preimage_mono e).trans (preimage_preimage_le_of_comp_eq ht U))
  obtain ⟨et, v, hv, hη⟩ := h U x
  obtain ⟨er, w, hw, hη'⟩ := h' U x
  let η := (pullbackPushforwardAdjunction k).unit.app I.sheaf
  have : IsIso (η.app (g ⁻¹ᵁ U)) := Scheme.Modules.Hom.isIso_iff_isIso_app.mp
    (squareZero_unit_isIso k hk I hI) _
  have heq : v = w :=
    (ConcreteCategory.bijective_of_isIso (η.app (g ⁻¹ᵁ U))).1 (hη.trans hη'.symm)
  subst w
  have eq := congrArg (V'.presheaf.map (homOfLE he).op) (hv.trans hw.symm)
  rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply, Scheme.Hom.appLE_map,
    Scheme.Hom.appLE_map] at eq
  exact eq

open Scheme.Modules in
/-- On one chart the formula gives a simply transitive action. The
comparison must be invertible for transitivity and freeness. -/
theorem liftTranslation_chartLaws
    {V V' : Scheme.{u}} (k : V ⟶ V') (hk : IsSquareZeroThickening k)
    (I : V'.IdealSheafData) (hI : k.ker = I) (a : V ⟶ Y)
    {L G C : Type (u + 1)} [Group G] [AddCommGroup C]
    (act : G → L → L) (g : L → (V' ⟶ Y)) (inj : Function.Injective g)
    (hg : ∀ s, k ≫ g s = a) (over : ∀ s t, g t ≫ q = g s ≫ q)
    (N : V.Modules) (e : Multiplicative C ≃* G)
    (E : C ≃+ ((Scheme.Modules.pullback a).obj (HodgeAtoms.schemeDifferentialPair q).1 ⟶ N))
    (c : N ⟶ (Scheme.Modules.pullback k).obj I.sheaf) [IsIso c]
    (formula : ∀ (z : G) (s : L),
      liftPerturbation q k I a (g s) (g (act z s)) (E (e.symm z).toAdd ≫ c)) :
    (∀ s, act 1 s = s) ∧ (∀ z w s, act (z * w) s = act z (act w s)) ∧
    Function.Bijective (fun x : G × L => (act x.1 x.2, x.2)) := by
  let Ω : Y.Modules := (HodgeAtoms.schemeDifferentialPair q).1
  let Θ (z : G) := E (e.symm z).toAdd ≫ c
  let dx (s : L) (U : Y.Opens) (x : Γ(Y, U)) :=
    ((Scheme.Modules.pullback a).obj Ω).val.map
      (homOfLE (preimage_preimage_le_of_comp_eq (hg s) U)).op
        (((pullbackPushforwardAdjunction a).unit.app Ω).app U
          ((HodgeAtoms.schemeDifferentialPair q).2.d x))
  let R (s t : L) (φ : (Scheme.Modules.pullback a).obj Ω ⟶ (Scheme.Modules.pullback k).obj I.sheaf) :=
    ∀ (U : Y.Opens) (x : Γ(Y, U)),
      let W := g s ⁻¹ᵁ U
      ∃ (h : W ≤ g t ⁻¹ᵁ U) (v : Γ(I.sheaf, W)),
        (g t).appLE U W h x = (g s).app U x + (show Γ(V', W) from I.sheafι.app W v) ∧
        ((pullbackPushforwardAdjunction k).unit.app I.sheaf).app W v =
          φ.app (k ⁻¹ᵁ W) (dx s U x)
  have step (s : L) (z : G) : R s (act z s) (Θ z) := by
    intro U x W
    obtain ⟨h, h', v, hv, he⟩ := formula z s U W
      (preimage_preimage_le_of_comp_eq (hg s) U) x
    rw [Scheme.Hom.appLE_eq_app] at hv
    exact ⟨h', v, hv, he⟩
  have unique (s t : L) (z : G) (h : R s t (Θ z)) : act z s = t :=
    inj (liftTranslate_unique k hk I hI a (g s) _ _ (hg s) (hg _) (hg t)
      (fun U x => (Θ z).app _ (dx s U x)) (step s z) h)
  have diff (s t : L) : ∃! φ, R s t φ :=
    squareZeroLiftDifference q k hk I hI a (g s) (g t) (hg s) (hg t) (over s t)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s
    apply unique
    have h0 : Θ 1 = 0 := by
      dsimp only [Θ]
      rw [map_one, show (1 : Multiplicative C).toAdd = 0 from rfl, map_zero, zero_comp]
    rw [h0]
    intro U x W
    refine ⟨le_rfl, 0, ?_, ?_⟩
    · rw [Scheme.Hom.appLE_eq_app, map_zero]
      exact (add_zero ((g s).app U x)).symm
    · rw [map_zero, Scheme.Modules.Hom.zero_app]
      rfl
  · intro z w s
    apply unique
    have hadd : Θ (z * w) = Θ z + Θ w := by
      dsimp only [Θ]
      rw [map_mul, show (e.symm z * e.symm w).toAdd =
        (e.symm z).toAdd + (e.symm w).toAdd from rfl, map_add, Preadditive.add_comp]
    rw [hadd]
    intro U x W
    obtain ⟨h₁, v, hv, ev⟩ := step s w U x
    obtain ⟨_, h₂, u, hu, eu⟩ := formula z (act w s) U W
      (preimage_preimage_le_of_comp_eq (hg s) U) x
    refine ⟨h₂, u + v, ?_, ?_⟩
    · rw [hu, hv, map_add, add_assoc]
      exact congrArg (fun z : Γ(V', W) => (g s).app U x + z)
        (add_comm (I.sheafι.app W v : Γ(V', W)) (I.sheafι.app W u : Γ(V', W)))
    · rw [map_add, Scheme.Modules.Hom.add_app]
      exact congrArg₂ (· + ·) eu ev
  · rintro ⟨z, s⟩ ⟨w, t⟩ heq
    obtain ⟨hact, rfl⟩ := Prod.mk.inj heq
    have h := step s z
    rw [hact] at h
    have he : Θ z = Θ w := (diff s _).unique h (step s w)
    have hzw : (e.symm z).toAdd = (e.symm w).toAdd := E.injective ((cancel_mono c).mp he)
    exact Prod.ext (e.symm.injective (congrArg Multiplicative.ofAdd hzw)) rfl
  · rintro ⟨t, s⟩
    obtain ⟨φ, hφ, -⟩ := diff s t
    let z := e (.ofAdd (E.symm (φ ≫ inv c)))
    have hz : Θ z = φ := by
      dsimp only [Θ, z]
      rw [MulEquiv.symm_apply_apply]
      change E (E.symm (φ ≫ inv c)) ≫ c = φ
      rw [AddEquiv.apply_symm_apply, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    exact ⟨(z, s), Prod.ext (unique s t z (hz.symm ▸ hφ)) rfl⟩

open Scheme.Modules in
/-- Pulling an ideal section through a second chart gives the pullback
of its image in the structure sheaf. -/
private theorem chartIdeal_map {A B : Scheme.{u}} (r : A ⟶ T') (w : B ⟶ A)
    (K : T'.IdealSheafData) :
    ∃ δ : (Scheme.Modules.pullback w).obj (K.comap r).sheaf ⟶ (K.comap (w ≫ r)).sheaf,
      ∀ (U : A.Opens) (s : Γ((K.comap r).sheaf, U)),
        (K.comap (w ≫ r)).sheafι.app (w ⁻¹ᵁ U)
          (δ.app _ (w.pullbackSections _ U s)) =
          w.app U ((K.comap r).sheafι.app U s) := by
  rw [Scheme.IdealSheafData.comap_comp]
  refine ⟨(K.comap r).pullbackSheafHom w, fun U s => ?_⟩
  rw [Scheme.Hom.pullbackSections_apply, Scheme.IdealSheafData.pullbackSheafHom_app_unit_app,
    Scheme.IdealSheafData.sheafι_app_sectionMk]

open Scheme.Modules in
/-- The ideal comparison for the outer rectangle agrees with the
composite of the two comparisons. -/
theorem chartIdeal_paste {A A' V V' : Scheme.{u}}
    (p : A ⟶ T) (r : A' ⟶ T') (k : A ⟶ A') (h : p ≫ i = k ≫ r)
    (u : V ⟶ A) (w : V' ⟶ A') (l : V ⟶ V') (e : u ≫ k = l ≫ w)
    (h' : (u ≫ p) ≫ i = l ≫ w ≫ r) (K : T'.IdealSheafData)
    (δ : (Scheme.Modules.pullback w).obj (K.comap r).sheaf ⟶ (K.comap (w ≫ r)).sheaf)
    (hδ : ∀ (U : A'.Opens) (s : Γ((K.comap r).sheaf, U)),
      (K.comap (w ≫ r)).sheafι.app (w ⁻¹ᵁ U)
        (δ.app _ (w.pullbackSections _ U s)) = w.app U ((K.comap r).sheafι.app U s)) :
    let J := (Scheme.Modules.pullback i).obj K.sheaf
    let φ := (pullbackCompIsoOfCommSq (CommSq.mk h)).hom.app K.sheaf ≫
      (Scheme.Modules.pullback k).map (K.pullbackSheafHom r)
    let ψ := (pullbackCompIsoOfCommSq (CommSq.mk h')).hom.app K.sheaf ≫
      (Scheme.Modules.pullback l).map (K.pullbackSheafHom (w ≫ r))
    let χ := (pullbackCompIsoOfCommSq (CommSq.mk e)).hom.app (K.comap r).sheaf ≫
      (Scheme.Modules.pullback l).map δ
    (pullbackComp u p).hom.app J ≫ ψ = (Scheme.Modules.pullback u).map φ ≫ χ := by
  intro J φ ψ χ
  have hδ' (U : T'.Opens) (s : Γ(K.sheaf, U)) :
      δ.app _ (w.pullbackSections _ (r ⁻¹ᵁ U)
        ((K.pullbackSheafHom r).app _ (r.pullbackSections _ U s))) =
      (K.pullbackSheafHom (w ≫ r)).app _ ((w ≫ r).pullbackSections _ U s) := by
    apply (K.comap (w ≫ r)).sheafι_app_injective ((w ≫ r) ⁻¹ᵁ U)
    refine (hδ (r ⁻¹ᵁ U) ((K.pullbackSheafHom r).app _ (r.pullbackSections _ U s))).trans ?_
    rw [Scheme.Hom.pullbackSections_apply, Scheme.Hom.pullbackSections_apply,
      Scheme.IdealSheafData.pullbackSheafHom_app_unit_app,
      Scheme.IdealSheafData.pullbackSheafHom_app_unit_app,
      Scheme.IdealSheafData.sheafι_app_sectionMk,
      Scheme.IdealSheafData.sheafι_app_sectionMk]
    rfl
  apply (cancel_epi ((pullbackComp u (p ≫ i)).inv.app K.sheaf ≫
    (Scheme.Modules.pullback u).map ((pullbackComp p i).inv.app K.sheaf))).mp
  apply pullback_hom_ext
  intro U s
  let Z := i ⁻¹ᵁ U
  let R := r ⁻¹ᵁ U
  let P := p ⁻¹ᵁ Z
  let D := u ⁻¹ᵁ P
  have hO : P ≤ k ⁻¹ᵁ R := (show (p ≫ i) ⁻¹ᵁ U ≤ (k ≫ r) ⁻¹ᵁ U by rw [h])
  have hD : D ≤ l ⁻¹ᵁ (w ⁻¹ᵁ R) :=
    (show ((u ≫ p) ≫ i) ⁻¹ᵁ U ≤ (l ≫ w ≫ r) ⁻¹ᵁ U by rw [h'])
  have hp := pullbackCompIsoOfCommSq_hom_app_pullbackSectionsLE (CommSq.mk h)
    K.sheaf U Z le_rfl R le_rfl P le_rfl hO s
  have hu := pullbackCompIsoOfCommSq_hom_app_pullbackSectionsLE (CommSq.mk h')
    K.sheaf U Z le_rfl (w ⁻¹ᵁ R) le_rfl D le_rfl hD s
  have hl := pullbackCompIsoOfCommSq_hom_app_pullbackSectionsLE (CommSq.mk e)
    (K.comap r).sheaf R P hO (w ⁻¹ᵁ R) le_rfl D le_rfl hD
    ((K.pullbackSheafHom r).app R (r.pullbackSections _ U s))
  let x := i.pullbackSectionsLE K.sheaf U Z le_rfl s
  let y := p.pullbackSectionsLE J Z P le_rfl x
  let z := u.pullbackSectionsLE _ P D le_rfl y
  let a := (K.pullbackSheafHom r).app R (r.pullbackSections _ U s)
  let b := (K.pullbackSheafHom (w ≫ r)).app (w ⁻¹ᵁ R) ((w ≫ r).pullbackSections _ U s)
  let t : Γ((Scheme.Modules.pullback (u ≫ p ≫ i)).obj K.sheaf, D) :=
    (u ≫ p ≫ i).pullbackSections K.sheaf U s
  let src := (pullbackComp u (p ≫ i)).inv.app K.sheaf ≫
    (Scheme.Modules.pullback u).map ((pullbackComp p i).inv.app K.sheaf)
  have hsrc : src.app D t = z := by
    dsimp only [src]
    rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
    dsimp only [z, y, x, D, P, Z]
    rw [Scheme.Hom.pullbackSectionsLE_self, Scheme.Hom.pullbackSectionsLE_self,
      Scheme.Hom.pullbackSectionsLE_self]
    exact (congrArg (((Scheme.Modules.pullback u).map
      ((pullbackComp p i).inv.app K.sheaf)).app D)
      ((p ≫ i).pullbackSections_comp K.sheaf U u s)).trans
        ((u.pullbackSections_naturality _ _ ((pullbackComp p i).inv.app K.sheaf)
          ((p ≫ i).pullbackSections K.sheaf U s)).trans
            (congrArg (u.pullbackSections _ P) (i.pullbackSections_comp K.sheaf U p s)))
  have hφ : φ.app P y = k.pullbackSectionsLE _ R P hO a := by
    dsimp only [φ, y, x, a]
    rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, hp,
      Scheme.Hom.pullbackSectionsLE_naturality, Scheme.Hom.pullbackSectionsLE_self]
  have hψ : ψ.app D (((pullbackComp u p).hom.app J).app D z) =
      l.pullbackSectionsLE _ (w ⁻¹ᵁ R) D hD b := by
    dsimp only [ψ, z, y, x, b]
    rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
      Scheme.Hom.pullbackSectionsLE_comp_hom, hu, Scheme.Hom.pullbackSectionsLE_naturality]
    exact congrArg (fun t => l.pullbackSectionsLE _ (w ⁻¹ᵁ R) D hD
      ((K.pullbackSheafHom (w ≫ r)).app _ t)) ((w ≫ r).pullbackSectionsLE_self _ U s)
  have hχ : χ.app D (((Scheme.Modules.pullback u).map φ).app D z) =
      l.pullbackSectionsLE _ (w ⁻¹ᵁ R) D hD b := by
    have nat := u.pullbackSectionsLE_naturality ((Scheme.Modules.pullback p).obj J) P D le_rfl φ y
    refine (congrArg (χ.app D) nat).trans ?_
    dsimp only [χ]
    rw [hφ, Scheme.Modules.Hom.comp_app,
      ConcreteCategory.comp_apply, hl, Scheme.Hom.pullbackSectionsLE_naturality,
      Scheme.Hom.pullbackSectionsLE_self]
    exact congrArg (l.pullbackSectionsLE _ (w ⁻¹ᵁ R) D hD) (hδ' U s)
  change (src ≫ (pullbackComp u p).hom.app J ≫ ψ).app D t =
    (src ≫ (Scheme.Modules.pullback u).map φ ≫ χ).app D t
  rw [Scheme.Modules.Hom.comp_app src, Scheme.Modules.Hom.comp_app src,
    ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, hsrc]
  simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
  exact hψ.trans hχ.symm

open Scheme.Modules in
/-- Base change of the all-opens perturbation formula. The map of ideals
need only carry pulled-back sections to the corresponding functions. -/
theorem liftTranslate_baseChange {A A' V V' : Scheme.{u}}
    (p : A ⟶ T) (r : A' ⟶ T') (k : A ⟶ A') (h : k ≫ r = p ≫ i)
    (u : V ⟶ A) (w : V' ⟶ A') (l : V ⟶ V') (e : u ≫ k = l ≫ w)
    (p' : V ⟶ T) (r' : V' ⟶ T') (hp : u ≫ p = p') (hr : w ≫ r = r')
    (h' : l ≫ r' = p' ≫ i) (hl : IsSquareZeroThickening l) (hI : l.ker = i.ker.comap r')
    (a : A ⟶ Y) (b : V ⟶ Y) (ha : u ≫ a = b)
    (g t : A' ⟶ Y) (g' t' : V' ⟶ Y)
    (hg : k ≫ g = a) (ht : k ≫ t = a) (hg' : l ≫ g' = b) (ht' : l ≫ t' = b)
    (hw : w ≫ g = g') :
    let Ω : Y.Modules := (HodgeAtoms.schemeDifferentialPair q).1
    let J := (Scheme.Modules.pullback i).obj i.ker.sheaf
    let I := i.ker.comap r
    let I' := i.ker.comap r'
    let φ := (pullbackCompIsoOfCommSq (CommSq.mk h.symm)).hom.app i.ker.sheaf ≫
      (Scheme.Modules.pullback k).map (i.ker.pullbackSheafHom r)
    let ψ := (pullbackCompIsoOfCommSq (CommSq.mk h'.symm)).hom.app i.ker.sheaf ≫
      (Scheme.Modules.pullback l).map (i.ker.pullbackSheafHom r')
    ∀ (θ : (Scheme.Modules.pullback a).obj Ω ⟶ (Scheme.Modules.pullback p).obj J)
      (θ' : (Scheme.Modules.pullback b).obj Ω ⟶ (Scheme.Modules.pullback p').obj J),
    θ' = (pullbackCongr ha).inv.app Ω ≫ (pullbackComp u a).inv.app Ω ≫
      (Scheme.Modules.pullback u).map θ ≫ (pullbackComp u p).hom.app J ≫
      (pullbackCongr hp).hom.app J →
    liftPerturbation q k I a g t (θ ≫ φ) →
    liftPerturbation q l I' b g' t' (θ' ≫ ψ) →
    w ≫ t = t' := by
  subst p' r' b g'
  intro Ω J I I' φ ψ θ θ' hθ hA hV
  obtain ⟨δ, hδ⟩ := chartIdeal_map r w i.ker
  let χ := (pullbackCompIsoOfCommSq (CommSq.mk e)).hom.app I.sheaf ≫
    (Scheme.Modules.pullback l).map δ
  have hpaste : (pullbackComp u p).hom.app J ≫ ψ = (Scheme.Modules.pullback u).map φ ≫ χ :=
    chartIdeal_paste i p r k h.symm u w l e h'.symm i.ker δ hδ
  have hθ' : θ' ≫ ψ = (pullbackComp u a).inv.app Ω ≫
      (Scheme.Modules.pullback u).map (θ ≫ φ) ≫ χ := by
    rw [hθ]
    simp only [pullbackCongr, eqToIso.inv, eqToIso.hom, eqToHom_refl, NatTrans.id_app,
      Category.id_comp, Category.comp_id, Category.assoc, hpaste, Functor.map_comp]
  have hwt : l ≫ w ≫ t = u ≫ a := by rw [← Category.assoc, ← e, Category.assoc, ht]
  let H (U : Y.Opens) := preimage_preimage_le_of_comp_eq hg' U
  let d := (HodgeAtoms.schemeDifferentialPair q).2
  have dx {V : Scheme.{u}} (f : V ⟶ Y) (U : Y.Opens) (W : V.Opens)
      (e : W ≤ f ⁻¹ᵁ U) (x : Γ(Y, U)) :
      f.pullbackSectionsLE Ω U W e (d.d x) =
        ((Scheme.Modules.pullback f).obj Ω).val.map (homOfLE e).op
          (((pullbackPushforwardAdjunction f).unit.app Ω).app U (d.d x)) :=
    (f.pullbackSectionsLE_apply Ω U W e (d.d x)).trans
      (congrArg (((Scheme.Modules.pullback f).obj Ω).presheaf.map (homOfLE e).op)
        (f.pullbackSections_apply Ω U (d.d x)))
  refine liftTranslate_unique l hl I' hI (u ≫ a) (w ≫ g) (w ≫ t) t' hg' hwt ht'
    (fun U x => (θ' ≫ ψ).app _ ((u ≫ a).pullbackSectionsLE Ω U _ (H U) (d.d x))) ?_ ?_
  · intro U x W
    let R := g ⁻¹ᵁ U
    have hR := preimage_preimage_le_of_comp_eq hg U
    have hW : l ⁻¹ᵁ W ≤ u ⁻¹ᵁ (k ⁻¹ᵁ R) := by
      change (l ≫ w) ⁻¹ᵁ R ≤ (u ≫ k) ⁻¹ᵁ R
      rw [e]
    obtain ⟨eg, et, v, hv, hv'⟩ := hA U R hR x
    let v' := δ.app _ (w.pullbackSections I.sheaf R v)
    refine ⟨w.preimage_mono et, v', ?_, ?_⟩
    · have hvw := congrArg (w.app R) hv
      rw [Scheme.Hom.appLE_eq_app] at hvw
      have he := Scheme.Hom.appLE_comp_appLE w t U R (w ⁻¹ᵁ R) et le_rfl
      rw [Scheme.Hom.appLE_eq_app] at he
      refine (congrArg (fun m : Γ(Y, U) ⟶ Γ(V', w ⁻¹ᵁ R) => m x) he.symm).trans ?_
      have hgcomp : (w ≫ g).app U x = w.app R (g.app U x) :=
        (congrArg (fun m : Γ(Y, U) ⟶ Γ(V', W) => m x) (Scheme.Hom.comp_app w g U)).trans
          (CommRingCat.comp_apply _ _ _)
      exact (CommRingCat.comp_apply _ _ _).trans (hvw.trans
        ((map_add (w.app R).hom _ _).trans (congrArg₂ (· + ·) hgcomp.symm (hδ R v).symm)))
    · have he := pullbackCompIsoOfCommSq_hom_app_pullbackSectionsLE (CommSq.mk e)
        I.sheaf R (k ⁻¹ᵁ R) le_rfl (w ⁻¹ᵁ R) le_rfl (l ⁻¹ᵁ W) hW le_rfl v
      have hχ : χ.app (l ⁻¹ᵁ W)
          (u.pullbackSectionsLE _ (k ⁻¹ᵁ R) _ hW (k.pullbackSections I.sheaf R v)) =
          l.pullbackSections I'.sheaf W v' := by
        dsimp only [χ, v']
        rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
          ← Scheme.Hom.pullbackSectionsLE_self k, he]
        rw [Scheme.Hom.pullbackSectionsLE_self w]
        exact (congrArg (((Scheme.Modules.pullback l).map δ).app (l ⁻¹ᵁ W))
          (l.pullbackSectionsLE_self _ (w ⁻¹ᵁ R) (w.pullbackSections I.sheaf R v))).trans
          (l.pullbackSections_naturality _ _ δ _)
      refine (l.pullbackSections_apply I'.sheaf W v').symm.trans (hχ.symm.trans ?_)
      have hx := (k.pullbackSections_apply I.sheaf R v).trans
        (hv'.trans (congrArg ((θ ≫ φ).app (k ⁻¹ᵁ R)) (dx a U _ hR x).symm))
      rw [hx, hθ', ← Category.assoc ((pullbackComp u a).inv.app Ω)]
      rw [Scheme.Modules.Hom.comp_app _ χ, ConcreteCategory.comp_apply]
      exact congrArg (χ.app (l ⁻¹ᵁ W))
        (a.pullbackComp_inv_app_comp_map_app_pullbackSectionsLE Ω U u (k ⁻¹ᵁ R) hR
          (θ ≫ φ) hW (d.d x)).symm
  · intro U x W
    obtain ⟨eg, et, v, hv, hv'⟩ := hV U W (H U) x
    rw [Scheme.Hom.appLE_eq_app] at hv
    exact ⟨et, v, hv, hv'.trans (congrArg ((θ' ≫ ψ).app (l ⁻¹ᵁ W))
      (dx (u ≫ a) U _ (H U) x).symm)⟩

/-- There is a unique abstract lift section along a square-zero chart pullback whose scheme
morphism satisfies `liftPerturbation` relative to `asScheme s` and `θ` composed with the
canonical base-change ideal comparison. -/
private theorem squareZeroLiftTranslateSection_existsUnique (b' : T' ⟶ B)
    {V V' : Scheme.{u}} (k : V ⟶ V') (p : V ⟶ T) (r : V' ⟶ T') (a : V ⟶ Y)
    {L : Type*} (asScheme : L → (V' ⟶ Y))
    (hinj : Function.Injective asScheme)
    (hcompat : IsPullback k p r i ∧ IsSquareZeroThickening k ∧ k.ker = i.ker.comap r ∧
      (∀ l, k ≫ asScheme l = a ∧ asScheme l ≫ q = r ≫ b') ∧
      (∀ (g : V' ⟶ Y), k ≫ g = a → g ≫ q = r ≫ b' → ∃ l, asScheme l = g))
    (θ : (Scheme.Modules.pullback a).obj (HodgeAtoms.schemeDifferentialPair q).1 ⟶
      (Scheme.Modules.pullback p).obj ((Scheme.Modules.pullback i).obj i.ker.sheaf))
    (s : L) :
    let comparison : (Scheme.Modules.pullback p).obj ((Scheme.Modules.pullback i).obj i.ker.sheaf) ⟶
        (Scheme.Modules.pullback k).obj (i.ker.comap r).sheaf :=
      ((Scheme.Modules.pullbackComp p i).app i.ker.sheaf).hom ≫
        ((Scheme.Modules.pullbackCongr hcompat.1.w.symm).app i.ker.sheaf).hom ≫
        ((Scheme.Modules.pullbackComp k r).app i.ker.sheaf).inv ≫
        (Scheme.Modules.pullback k).map (i.ker.pullbackSheafHom r)
    ∃! t : L, liftPerturbation q k (i.ker.comap r) a (asScheme s) (asScheme t) (θ ≫ comparison) := by
  intro comparison
  obtain ⟨g', hg'1, hg'2, hg'p⟩ := squareZeroSchemeLift_translate q k hcompat.2.1
    (i.ker.comap r) hcompat.2.2.1 a (asScheme s) (hcompat.2.2.2.1 s).1 (θ ≫ comparison)
  obtain ⟨t, ht⟩ := hcompat.2.2.2.2 g' hg'1 (hg'2.trans (hcompat.2.2.2.1 s).2)
  have htp : liftPerturbation q k (i.ker.comap r) a (asScheme s) (asScheme t) (θ ≫ comparison) := by
    rw [ht]
    exact hg'p
  refine ⟨t, htp, fun t' ht' => ?_⟩
  apply hinj
  let Ω := (HodgeAtoms.schemeDifferentialPair q).1
  let d := (HodgeAtoms.schemeDifferentialPair q).2
  let dx (U : Y.Opens) (x : Γ(Y, U)) :=
    ((Scheme.Modules.pullback a).obj Ω).val.map
      (homOfLE (preimage_preimage_le_of_comp_eq (hcompat.2.2.2.1 s).1 U)).op
      (((Scheme.Modules.pullbackPushforwardAdjunction a).unit.app Ω).app U (d.d x))
  have hpert (u : L)
      (hu : liftPerturbation q k (i.ker.comap r) a (asScheme s) (asScheme u) (θ ≫ comparison)) :
      ∀ (U : Y.Opens) (x : Γ(Y, U)),
        let W := asScheme s ⁻¹ᵁ U
        ∃ (e : W ≤ asScheme u ⁻¹ᵁ U) (v : Γ((i.ker.comap r).sheaf, W)),
          (asScheme u).appLE U W e x =
            (asScheme s).app U x + (show Γ(V', W) from (i.ker.comap r).sheafι.app W v) ∧
          ((Scheme.Modules.pullbackPushforwardAdjunction k).unit.app (i.ker.comap r).sheaf).app W v =
            (θ ≫ comparison).app (k ⁻¹ᵁ W) (dx U x) := by
    intro U x W
    obtain ⟨_, e, v, hv, hunit⟩ :=
      hu U W (preimage_preimage_le_of_comp_eq (hcompat.2.2.2.1 s).1 U) x
    rw [Scheme.Hom.appLE_eq_app] at hv
    exact ⟨e, v, hv, hunit⟩
  exact liftTranslate_unique k hcompat.2.1 (i.ker.comap r) hcompat.2.2.1 a
    (asScheme s) (asScheme t') (asScheme t)
    (hcompat.2.2.2.1 s).1 (hcompat.2.2.2.1 t').1 (hcompat.2.2.2.1 t).1
    (fun U x => (θ ≫ comparison).app _ (dx U x))
    (hpert t' ht') (hpert t htp)

/-- The unique abstract lift section along a square-zero chart pullback whose scheme
morphism satisfies `liftPerturbation` relative to `asScheme s` and `θ` composed with
the canonical base-change ideal comparison. -/
def squareZeroLiftTranslateSection (b' : T' ⟶ B)
    {V V' : Scheme.{u}} (k : V ⟶ V') (p : V ⟶ T) (r : V' ⟶ T') (a : V ⟶ Y)
    {L : Type*} (asScheme : L → (V' ⟶ Y))
    (hinj : Function.Injective asScheme)
    (hcompat : IsPullback k p r i ∧ IsSquareZeroThickening k ∧ k.ker = i.ker.comap r ∧
      (∀ l, k ≫ asScheme l = a ∧ asScheme l ≫ q = r ≫ b') ∧
      (∀ (g : V' ⟶ Y), k ≫ g = a → g ≫ q = r ≫ b' → ∃ l, asScheme l = g))
    (θ : (Scheme.Modules.pullback a).obj (HodgeAtoms.schemeDifferentialPair q).1 ⟶
      (Scheme.Modules.pullback p).obj ((Scheme.Modules.pullback i).obj i.ker.sheaf))
    (s : L) : L :=
  (squareZeroLiftTranslateSection_existsUnique i q b' k p r a asScheme hinj hcompat θ s).choose

/-- The translated lift section produced by `squareZeroLiftTranslateSection` satisfies
`liftPerturbation`. -/
theorem squareZeroLiftTranslateSection_perturbation (b' : T' ⟶ B)
    {V V' : Scheme.{u}} (k : V ⟶ V') (p : V ⟶ T) (r : V' ⟶ T') (a : V ⟶ Y)
    {L : Type*} (asScheme : L → (V' ⟶ Y))
    (hinj : Function.Injective asScheme)
    (hcompat : IsPullback k p r i ∧ IsSquareZeroThickening k ∧ k.ker = i.ker.comap r ∧
      (∀ l, k ≫ asScheme l = a ∧ asScheme l ≫ q = r ≫ b') ∧
      (∀ (g : V' ⟶ Y), k ≫ g = a → g ≫ q = r ≫ b' → ∃ l, asScheme l = g))
    (θ : (Scheme.Modules.pullback a).obj (HodgeAtoms.schemeDifferentialPair q).1 ⟶
      (Scheme.Modules.pullback p).obj ((Scheme.Modules.pullback i).obj i.ker.sheaf))
    (s : L) :
    liftPerturbation q k (i.ker.comap r) a (asScheme s)
      (asScheme (squareZeroLiftTranslateSection i q b' k p r a asScheme hinj hcompat θ s))
      (θ ≫ ((Scheme.Modules.pullbackComp p i).app i.ker.sheaf).hom ≫
        ((Scheme.Modules.pullbackCongr hcompat.1.w.symm).app i.ker.sheaf).hom ≫
        ((Scheme.Modules.pullbackComp k r).app i.ker.sheaf).inv ≫
        (Scheme.Modules.pullback k).map (i.ker.pullbackSheafHom r)) := by
  exact (squareZeroLiftTranslateSection_existsUnique i q b' k p r a asScheme hinj hcompat θ s).choose_spec.1

end HodgeAtoms.Stack
