module

public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.flat_pullback_compat.section_divisor_flat_pullback_local_orders.vertical
public import Mathlib.Topology.Irreducible
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import TauCeti.AlgebraicGeometry.LineBundle.RationalTrivialization
import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
import HodgeAtoms.Nodes.«def».chow.unit_trivializationGeneratorRationalUnit_self
import HodgeAtoms.Nodes.«def».chow.first_chern_cap_commute.normal_case
import TauCeti.AlgebraicGeometry.Morphisms.StalkMap
import TauCeti.AlgebraicGeometry.Scheme.FunctionField

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- A morphism of integral schemes whose stalk map at some point is injective is dominant. -/
theorem isDominant_of_stalkMap_injective
    {U V : Scheme.{u}} [IsIntegral U] [IsIntegral V]
    (θ : U ⟶ V) (u : U) (hinj : Function.Injective (θ.stalkMap u).hom) :
    IsDominant θ := by
  refine ⟨fun y => ?_⟩
  have hgen : θ (genericPoint U) = genericPoint V := by
    by_contra hne
    have hnot : genericPoint V ∉ closure ({θ (genericPoint U)} : Set V) := by
      intro hmem
      have hspec : θ (genericPoint U) ⤳ genericPoint V := specializes_iff_mem_closure.mpr hmem
      have hspec' : genericPoint V ⤳ θ (genericPoint U) :=
        (genericPoint_spec V).specializes (Set.mem_univ _)
      exact hne (hspec.antisymm hspec').eq
    let W : V.Opens := ⟨(closure ({θ (genericPoint U)} : Set V))ᶜ, isClosed_closure.isOpen_compl⟩
    have hWne : (W : Set V).Nonempty := ⟨genericPoint V, hnot⟩
    obtain ⟨_, ⟨W₀, hW₀aff, rfl⟩, huW₀, -⟩ :=
      V.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (θ u)) isOpen_univ
    obtain ⟨z, hzW₀, hzW⟩ : ∃ z, z ∈ W₀ ∧ z ∈ W :=
      ⟨genericPoint V,
        ((genericPoint_spec V).specializes (Set.mem_univ _)).mem_open W₀.isOpen huW₀, hnot⟩
    obtain ⟨r, hDW, hzD⟩ := hW₀aff.exists_basicOpen_le (⟨z, hzW⟩ : W) hzW₀
    have hθgen_W₀ : θ (genericPoint U) ∈ W₀ :=
      (((genericPoint_spec U).specializes (Set.mem_univ u)).map θ.continuous).mem_open
        W₀.isOpen huW₀
    have hθgen_not_D : θ (genericPoint U) ∉ V.basicOpen r := fun hmem =>
      hDW hmem (subset_closure (Set.mem_singleton _))
    have hzero_gen : U.presheaf.germ (θ ⁻¹ᵁ W₀) (genericPoint U) hθgen_W₀ (θ.app W₀ r) = 0 := by
      by_contra hnz
      have hmemU : genericPoint U ∈ U.basicOpen (θ.app W₀ r) := by
        rw [U.mem_basicOpen (θ.app W₀ r) (genericPoint U) hθgen_W₀]
        exact isUnit_iff_ne_zero.mpr hnz
      rw [← Scheme.preimage_basicOpen] at hmemU
      exact hθgen_not_D hmemU
    have : Nonempty (θ ⁻¹ᵁ W₀) := ⟨⟨u, huW₀⟩⟩
    have happ_zero : θ.app W₀ r = 0 := by
      apply U.germToFunctionField_injective (θ ⁻¹ᵁ W₀)
      simpa using hzero_gen
    have hgerm_zero : V.presheaf.germ W₀ (θ u) huW₀ r = 0 := by
      apply hinj
      rw [map_zero]
      have hgm := congrArg (fun f => f.hom r) (Scheme.Hom.germ_stalkMap θ W₀ u huW₀)
      exact hgm.trans (by simp [happ_zero])
    have : Nonempty W₀ := ⟨⟨θ u, huW₀⟩⟩
    have hr_zero : r = 0 := by
      have hfg : V.germToFunctionField W₀ r = 0 := by
        have h1 : algebraMap (V.presheaf.stalk (θ u)) V.functionField
            (V.presheaf.germ W₀ (θ u) huW₀ r) = V.germToFunctionField W₀ r := by
          simp
        rw [← h1, hgerm_zero, map_zero]
      exact V.germToFunctionField_injective W₀ (by simpa using hfg)
    simp [hr_zero] at hzD
  have hmem : y ∈ closure ({θ (genericPoint U)} : Set V) := by
    rw [hgen]
    exact specializes_iff_mem_closure.mp ((genericPoint_spec V).specializes (Set.mem_univ y))
  exact closure_mono (Set.singleton_subset_iff.mpr (Set.mem_range_self _)) hmem

/-- On integral schemes, the preimage of a dense open under a dominant morphism is dense. -/
theorem dense_preimage_of_isDominant
    {U V : Scheme.{u}} [IsIntegral U] [IsIntegral V]
    (θ : U ⟶ V) [IsDominant θ] {OV : V.Opens} (hOV : Dense (OV : Set V)) :
    Dense ((θ ⁻¹ᵁ OV) : Set U) := by
  have hne : ((θ ⁻¹ᵁ OV) : Set U).Nonempty := by
    have hrange : DenseRange θ := IsDominant.denseRange
    obtain ⟨_, hmem, ⟨u, rfl⟩⟩ := hrange.inter_open_nonempty OV OV.isOpen hOV.nonempty
    exact ⟨u, hmem⟩
  exact (θ ⁻¹ᵁ OV).isOpen.dense hne

/-- The pulled-back rank-one trivialization on `θ ⁻¹ᵁ W` whose distinguished basis
section is literally `θ.pullbackSections MV W (trivializationGenerator MV e)`. -/
noncomputable def pullbackTriv
    {U V : Scheme.{u}} (θ : U ⟶ V) (MV : V.Modules) {W : V.Opens}
    (e : _root_.SheafOfModules.free (R := V.ringCatSheaf.over W) PUnit ≅ MV.over W) :
    _root_.SheafOfModules.free (R := U.ringCatSheaf.over (θ ⁻¹ᵁ W)) PUnit ≅
      ((Scheme.Modules.pullback θ).obj MV).over (θ ⁻¹ᵁ W) := by
  let MU : U.Modules := (Scheme.Modules.pullback θ).obj MV
  let t0 : _root_.SheafOfModules.free (R := U.ringCatSheaf.over (θ ⁻¹ᵁ W)) PUnit ≅
      MU.over (θ ⁻¹ᵁ W) :=
    (Scheme.Modules.overIsoFreeOfRestrictIsoFree MU (θ ⁻¹ᵁ W)
      ((Scheme.Modules.unitIsoRestrictPullback θ le_rfl
          (TauCeti.SheafOfModules.LocalTrivializations.unitIsoRestrict e)).symm ≪≫
        (TauCeti.SheafOfModules.freePUnitIsoUnit _).symm)).symm
  let s : Γ(MU, θ ⁻¹ᵁ W) := θ.pullbackSections MV W (Scheme.Modules.trivializationGenerator MV e)
  let r : Γ(U, θ ⁻¹ᵁ W) := Scheme.Modules.trivializationCoordinate MU t0 (𝟙 (θ ⁻¹ᵁ W)) s
  have hr : IsUnit r :=
    HodgeAtoms.Chow.FirstChernCapCommute.isUnit_trivializationCoordinate_pullbackUnitSection θ MV e
  have hs : s = r • Scheme.Modules.trivializationGenerator MU t0 := by
    have h1 := Scheme.Modules.eq_trivializationCoordinate_smul_map_trivializationGenerator
      MU t0 (𝟙 (θ ⁻¹ᵁ W)) s
    rwa [op_id, MU.presheaf.map_id, ConcreteCategory.id_apply] at h1
  let sec : (MU.over (θ ⁻¹ᵁ W)).sections :=
    { val := fun A => MU.presheaf.map A.unop.hom.op s
      property := fun {A B} f => by
        change MU.presheaf.map f.unop.left.op (MU.presheaf.map A.unop.hom.op s) =
          MU.presheaf.map B.unop.hom.op s
        rw [← CategoryTheory.Functor.map_comp_apply]
        have hcomp : B.unop.hom = f.unop.left ≫ A.unop.hom := (Over.w f.unop).symm
        rw [hcomp]
        rfl }
  have hbij : ∀ A : (Over (θ ⁻¹ᵁ W))ᵒᵖ,
      Function.Bijective fun a : (U.ringCatSheaf.over (θ ⁻¹ᵁ W)).obj.obj A =>
        a • sec.eval A := by
    intro A
    have hsecA : (sec.eval A : Γ(MU, A.unop.left)) = U.presheaf.map A.unop.hom.op r •
        MU.presheaf.map A.unop.hom.op (Scheme.Modules.trivializationGenerator MU t0) := by
      change MU.presheaf.map A.unop.hom.op s = _
      rw [hs]
      exact MU.val.map_smul A.unop.hom.op r _
    have hunitA : IsUnit (U.presheaf.map A.unop.hom.op r) :=
      hr.map (U.presheaf.map A.unop.hom.op).hom
    have huniq := fun m =>
      Scheme.Modules.existsUnique_eq_smul_map_trivializationGenerator MU t0 A.unop.hom m
    constructor
    · intro a b hab
      let a' : Γ(U, A.unop.left) := a
      let b' : Γ(U, A.unop.left) := b
      have hab' : a' • (MU.presheaf.map A.unop.hom.op s : Γ(MU, A.unop.left)) =
          b' • (MU.presheaf.map A.unop.hom.op s : Γ(MU, A.unop.left)) := hab
      have hsecA' : (MU.presheaf.map A.unop.hom.op s : Γ(MU, A.unop.left)) =
          U.presheaf.map A.unop.hom.op r •
            MU.presheaf.map A.unop.hom.op (Scheme.Modules.trivializationGenerator MU t0) :=
        hsecA
      rw [hsecA', smul_smul, smul_smul] at hab'
      have h := (huniq ((a' * U.presheaf.map A.unop.hom.op r) •
        MU.presheaf.map A.unop.hom.op (Scheme.Modules.trivializationGenerator MU t0))).unique rfl
        hab'
      exact hunitA.mul_right_cancel h
    · intro m
      obtain ⟨c, hc, -⟩ := huniq m
      refine ⟨c * ((hunitA.unit⁻¹ : Γ(U, A.unop.left)ˣ) : Γ(U, A.unop.left)), ?_⟩
      change (c * ((hunitA.unit⁻¹ : Γ(U, A.unop.left)ˣ) : Γ(U, A.unop.left))) •
        (MU.presheaf.map A.unop.hom.op s : Γ(MU, A.unop.left)) = m
      have hsecA' : (MU.presheaf.map A.unop.hom.op s : Γ(MU, A.unop.left)) =
          U.presheaf.map A.unop.hom.op r •
            MU.presheaf.map A.unop.hom.op (Scheme.Modules.trivializationGenerator MU t0) :=
        hsecA
      rw [hsecA', smul_smul, mul_assoc,
        show ((hunitA.unit⁻¹ : Γ(U, A.unop.left)ˣ) : Γ(U, A.unop.left)) *
          U.presheaf.map A.unop.hom.op r = 1 from hunitA.unit.inv_val,
        mul_one, hc]
  have : IsIso ((MU.over (θ ⁻¹ᵁ W)).unitHomEquiv.symm sec) :=
    TauCeti.SheafOfModules.isIso_unitHomEquiv_symm sec hbij
  exact TauCeti.SheafOfModules.freePUnitIsoUnit _ ≪≫
    asIso ((MU.over (θ ⁻¹ᵁ W)).unitHomEquiv.symm sec)

/-- The distinguished basis section of `pullbackTriv θ MV e` is literally
`θ.pullbackSections MV W (trivializationGenerator MV e)`. -/
theorem trivializationGenerator_pullbackTriv
    {U V : Scheme.{u}} (θ : U ⟶ V) (MV : V.Modules) {W : V.Opens}
    (e : _root_.SheafOfModules.free (R := V.ringCatSheaf.over W) PUnit ≅ MV.over W) :
    Scheme.Modules.trivializationGenerator ((Scheme.Modules.pullback θ).obj MV)
        (pullbackTriv θ MV e) =
      θ.pullbackSections MV W (Scheme.Modules.trivializationGenerator MV e) := by
  let MU : U.Modules := (Scheme.Modules.pullback θ).obj MV
  let t0 : _root_.SheafOfModules.free (R := U.ringCatSheaf.over (θ ⁻¹ᵁ W)) PUnit ≅
      MU.over (θ ⁻¹ᵁ W) := pullbackTriv θ MV e
  let s : Γ(MU, θ ⁻¹ᵁ W) := θ.pullbackSections MV W (Scheme.Modules.trivializationGenerator MV e)
  apply (Scheme.Modules.trivializationCoordinate MU t0 (𝟙 (θ ⁻¹ᵁ W))).injective
  rw [Scheme.Modules.trivializationCoordinate_trivializationGenerator]
  -- Evaluate `t0.hom ∘ freePUnitIsoUnit.inv` at `1` to get `s`.
  have hgen : (t0.hom.val.app (op (Over.mk (𝟙 (θ ⁻¹ᵁ W)))))
      ((TauCeti.SheafOfModules.freePUnitIsoUnit _).inv.val.app (op (Over.mk (𝟙 (θ ⁻¹ᵁ W))))
        (1 : (U.ringCatSheaf.over (θ ⁻¹ᵁ W)).obj.obj (op (Over.mk (𝟙 (θ ⁻¹ᵁ W)))))) = s := by
    have hcomp : (TauCeti.SheafOfModules.freePUnitIsoUnit _).inv ≫ t0.hom =
        (MU.over (θ ⁻¹ᵁ W)).unitHomEquiv.symm
          { val := fun A => MU.presheaf.map A.unop.hom.op s
            property := fun {A B} f => by
              change MU.presheaf.map f.unop.left.op (MU.presheaf.map A.unop.hom.op s) =
                MU.presheaf.map B.unop.hom.op s
              rw [← CategoryTheory.Functor.map_comp_apply]
              have hcomp : B.unop.hom = f.unop.left ≫ A.unop.hom := (Over.w f.unop).symm
              rw [hcomp]
              rfl } := by
      simp only [t0, pullbackTriv, Iso.trans_hom, asIso_hom]
      rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    have h := congrArg (fun φ => (φ.val.app (op (Over.mk (𝟙 (θ ⁻¹ᵁ W)))))
      (1 : (U.ringCatSheaf.over (θ ⁻¹ᵁ W)).obj.obj (op (Over.mk (𝟙 (θ ⁻¹ᵁ W)))))) hcomp
    have hunit :
        (((MU.over (θ ⁻¹ᵁ W)).unitHomEquiv.symm
          { val := fun A => MU.presheaf.map A.unop.hom.op s
            property := fun {A B} f => by
              change MU.presheaf.map f.unop.left.op (MU.presheaf.map A.unop.hom.op s) =
                MU.presheaf.map B.unop.hom.op s
              rw [← CategoryTheory.Functor.map_comp_apply]
              have hcomp : B.unop.hom = f.unop.left ≫ A.unop.hom := (Over.w f.unop).symm
              rw [hcomp]
              rfl }).val.app (op (Over.mk (𝟙 (θ ⁻¹ᵁ W)))))
          (1 : (U.ringCatSheaf.over (θ ⁻¹ᵁ W)).obj.obj (op (Over.mk (𝟙 (θ ⁻¹ᵁ W))))) = s := by
      have h1 := congrArg (fun sec => sec.eval (op (Over.mk (𝟙 (θ ⁻¹ᵁ W)))))
        ((MU.over (θ ⁻¹ᵁ W)).unitHomEquiv.apply_symm_apply
          { val := fun A => MU.presheaf.map A.unop.hom.op s
            property := fun {A B} f => by
              change MU.presheaf.map f.unop.left.op (MU.presheaf.map A.unop.hom.op s) =
                MU.presheaf.map B.unop.hom.op s
              rw [← CategoryTheory.Functor.map_comp_apply]
              have hcomp : B.unop.hom = f.unop.left ≫ A.unop.hom := (Over.w f.unop).symm
              rw [hcomp]
              rfl })
      change _ = MU.presheaf.map (𝟙 (θ ⁻¹ᵁ W)).op s at h1
      rw [op_id, MU.presheaf.map_id, ConcreteCategory.id_apply] at h1
      exact h1
    exact h.trans hunit
  change 1 = (Scheme.Modules.trivializationCoordinate MU t0 (𝟙 (θ ⁻¹ᵁ W))) s
  rw [← hgen]
  have hcoord : (Scheme.Modules.trivializationCoordinate MU t0 (𝟙 (θ ⁻¹ᵁ W)))
      ((t0.hom.val.app (op (Over.mk (𝟙 (θ ⁻¹ᵁ W)))))
        ((TauCeti.SheafOfModules.freePUnitIsoUnit _).inv.val.app (op (Over.mk (𝟙 (θ ⁻¹ᵁ W))))
          (1 : (U.ringCatSheaf.over (θ ⁻¹ᵁ W)).obj.obj (op (Over.mk (𝟙 (θ ⁻¹ᵁ W))))))) = 1 :=
    (Scheme.Modules.trivializationCoordinate_apply MU t0 (𝟙 (θ ⁻¹ᵁ W)) _).trans (by
      let e0 := (TauCeti.SheafOfModules.freePUnitIsoUnit _).symm ≪≫ t0
      have ht0 : t0 = TauCeti.SheafOfModules.freePUnitIsoUnit _ ≪≫ e0 := by
        simp [e0]
      have hiso : Scheme.Modules.trivializationCoordinateIso MU t0 = e0.symm := by
        rw [ht0]
        exact Scheme.Modules.trivializationCoordinateIso_freePUnitIsoUnit_trans MU e0
      have hcomp : ((TauCeti.SheafOfModules.freePUnitIsoUnit _).inv ≫ t0.hom ≫
          (Scheme.Modules.trivializationCoordinateIso MU t0).hom) = 𝟙 _ := by
        rw [hiso, Iso.symm_hom]
        exact e0.hom_inv_id
      exact congrArg (fun φ => (φ.val.app (op (Over.mk (𝟙 (θ ⁻¹ᵁ W)))))
        (1 : (U.ringCatSheaf.over (θ ⁻¹ᵁ W)).obj.obj (op (Over.mk (𝟙 (θ ⁻¹ᵁ W)))))) hcomp)
  exact hcoord.symm

/-- For a dominant morphism `θ : U ⟶ V` of integral locally Noetherian schemes sending
a codimension-1 point `u` with DVR stalk to a codimension-1 point `v` with DVR stalk,
if the stalk map does not kill a uniformizer of `O_{V, v}`, then the divisor coefficient
of a pulled-back rational trivialization scales by the ramification index `e`. -/
theorem rationalSectionDivisor_pullbackTriv_eq_mul_of_dvr
    {U V : Scheme.{u}} [IsIntegral U] [IsLocallyNoetherian U]
    [IsIntegral V] [IsLocallyNoetherian V]
    (θ : U ⟶ V) [IsDominant θ]
    (u : U) (hu : Order.coheight u = 1)
    (v : V) (hv : Order.coheight v = 1) (hθu : θ u = v)
    [IsDiscreteValuationRing (U.presheaf.stalk u)]
    [IsDiscreteValuationRing (V.presheaf.stalk v)]
    (ϖ : V.presheaf.stalk v) (hϖ : Irreducible ϖ)
    (hφϖ : (θ.stalkMap u).hom
      (RingEquiv.cast (R := fun t => ↥(V.presheaf.stalk t)) hθu.symm ϖ) ≠ 0)
    (MV : V.Modules) [SheafOfModules.isInvertible V MV]
    {OV : V.Opens}
    (eV : _root_.SheafOfModules.free (R := V.ringCatSheaf.over OV) PUnit ≅ MV.over OV)
    (hOV : Dense (OV : Set V)) :
    ∃ e : ℕ, e ≠ 0 ∧
      (∀ (g : V.functionField), g ≠ 0 →
        Scheme.ord (Scheme.Hom.functionFieldMap θ g) u = (e : ℤ) * Scheme.ord g v) ∧
      HodgeAtoms.Chow.rationalSectionDivisor ((Scheme.Modules.pullback θ).obj MV)
          (pullbackTriv θ MV eV) (dense_preimage_of_isDominant θ hOV) u =
        (e : ℤ) * HodgeAtoms.Chow.rationalSectionDivisor MV eV hOV v := by
  let MU : U.Modules := (Scheme.Modules.pullback θ).obj MV
  let hOU : Dense ((θ ⁻¹ᵁ OV) : Set U) := dense_preimage_of_isDominant θ hOV
  let eU := pullbackTriv θ MV eV
  refine rationalSectionDivisor_pullback_eq_mul_of_dvr θ u hu v hv hθu ϖ hϖ hφϖ
    MV eV hOV MU eU hOU ?_
  intro WV _ tV hvWV
  have huWV : u ∈ θ ⁻¹ᵁ WV := by simpa [hθu] using hvWV
  have : Nonempty (θ ⁻¹ᵁ WV) := ⟨⟨u, huWV⟩⟩
  let tU := pullbackTriv θ MV tV
  refine ⟨tU, ?_⟩
  let O' : V.Opens := WV ⊓ OV
  have hO'ne : (O' : Set V).Nonempty :=
    hOV.inter_open_nonempty WV WV.isOpen ⟨v, hvWV⟩
  have : Nonempty O' := hO'ne.to_subtype
  have : Nonempty (θ ⁻¹ᵁ O' : U.Opens) :=
    (dense_preimage_of_isDominant θ (O'.isOpen.dense hO'ne)).nonempty.to_subtype
  have : Nonempty OV := hOV.nonempty.to_subtype
  have : Nonempty (θ ⁻¹ᵁ OV : U.Opens) := hOU.nonempty.to_subtype
  obtain ⟨r, hr, -⟩ := Scheme.Modules.existsUnique_map_trivializationGenerator_eq_smul
    MV tV eV (homOfLE inf_le_left) (homOfLE inf_le_right)
  have hV_unit :
      (Scheme.Modules.trivializationGeneratorRationalUnit MV eV hOV tV : V.functionField) =
        V.germToFunctionField O' (r : Γ(V, O')) := by
    have hrat := congrArg (Scheme.Modules.rationalFunction MV eV hOV O') hr
    rw [Scheme.Modules.rationalFunction_smul, Scheme.Modules.rationalFunction_map,
      Scheme.Modules.rationalFunction_map,
      ← Scheme.Modules.coe_trivializationGeneratorRationalUnit,
      ← Scheme.Modules.coe_trivializationGeneratorRationalUnit,
      HodgeAtoms.Chow.trivializationGeneratorRationalUnit_self MV eV hOV] at hrat
    simpa using hrat
  have hU_rel :
      MU.presheaf.map (homOfLE (by intro x hx; exact hx.1 : θ ⁻¹ᵁ O' ≤ θ ⁻¹ᵁ WV)).op
        (Scheme.Modules.trivializationGenerator MU tU) =
      θ.app O' (r : Γ(V, O')) •
        MU.presheaf.map (homOfLE (by intro x hx; exact hx.2 : θ ⁻¹ᵁ O' ≤ θ ⁻¹ᵁ OV)).op
          (Scheme.Modules.trivializationGenerator MU eU) := by
    rw [trivializationGenerator_pullbackTriv, trivializationGenerator_pullbackTriv]
    exact HodgeAtoms.Chow.FirstChernCapCommute.pullbackUnitSection_transition_unit
      θ MV (homOfLE inf_le_left) (homOfLE inf_le_right)
      (Scheme.Modules.trivializationGenerator MV tV)
      (Scheme.Modules.trivializationGenerator MV eV) (r : Γ(V, O')) hr
  have hU_unit :
      (Scheme.Modules.trivializationGeneratorRationalUnit MU eU hOU tU : U.functionField) =
        U.germToFunctionField (θ ⁻¹ᵁ O') (θ.app O' (r : Γ(V, O'))) := by
    have hrat := congrArg (Scheme.Modules.rationalFunction MU eU hOU (θ ⁻¹ᵁ O')) hU_rel
    rw [Scheme.Modules.rationalFunction_smul, Scheme.Modules.rationalFunction_map,
      Scheme.Modules.rationalFunction_map,
      ← Scheme.Modules.coe_trivializationGeneratorRationalUnit,
      ← Scheme.Modules.coe_trivializationGeneratorRationalUnit,
      HodgeAtoms.Chow.trivializationGeneratorRationalUnit_self MU eU hOU] at hrat
    simpa using hrat
  rw [hU_unit, hV_unit]
  exact (congrArg (fun φ => φ.hom (r : Γ(V, O')))
    (Scheme.Hom.germToFunctionField_functionFieldMap θ O')).symm

end HodgeAtoms.Stack
