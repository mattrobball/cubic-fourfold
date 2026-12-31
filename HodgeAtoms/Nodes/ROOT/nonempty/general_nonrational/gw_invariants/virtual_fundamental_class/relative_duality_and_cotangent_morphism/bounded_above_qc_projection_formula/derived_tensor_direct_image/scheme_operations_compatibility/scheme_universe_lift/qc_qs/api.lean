module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.scheme_universe_lift
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.scheme_universe_lift
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import TauCeti.AlgebraicGeometry.Morphisms.QuasiCompact

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

namespace HodgeAtoms.SchemeEtaleZariski

universe u

theorem schemeULift_toLocallyRingedSpace_eq (X : Scheme.{u}) :
    (schemeULift X).toLocallyRingedSpace = locallyRingedSpaceULift X.toLocallyRingedSpace := by
  rfl

theorem schemeULift_carrier_type (X : Scheme.{u}) :
    ↥(schemeULift X) = ULift.{u + 1} ↥X := by
  rfl

theorem schemeULiftMap_base_apply_cast {X S : Scheme.{u}} (f : X ⟶ S)
    (x : ULift.{u + 1} ↥X) :
    (schemeULiftMap f).base (cast (schemeULift_carrier_type X).symm x) =
      cast (schemeULift_carrier_type S).symm (ULift.up (f.base (ULift.down x))) := by
  rfl

private lemma cast_symm_cast {α β : Type (u + 1)} (h : α = β) (a : α) :
    cast h.symm (cast h a) = a := by
  cases h
  rfl

private lemma cast_cast_symm {α β : Type (u + 1)} (h : α = β) (b : β) :
    cast h (cast h.symm b) = b := by
  cases h
  rfl

private noncomputable def schemeULiftCarrierEquiv (X : Scheme.{u}) :
    (schemeULift X) ≃ ULift.{u + 1} ↥X :=
  Equiv.cast (schemeULift_carrier_type X)

/-- The canonical homeomorphism from the universe lift of a scheme to the scheme. -/
noncomputable def schemeULiftHomeomorph (X : Scheme.{u}) : (schemeULift X) ≃ₜ X where
  toFun x := (schemeULiftCarrierEquiv X x).down
  invFun x := (schemeULiftCarrierEquiv X).symm (ULift.up x)
  left_inv x := by
    change (schemeULiftCarrierEquiv X).symm (ULift.up ((schemeULiftCarrierEquiv X x).down)) = x
    rw [← ULift.up_down (schemeULiftCarrierEquiv X x), (schemeULiftCarrierEquiv X).symm_apply_apply]
  right_inv x := by
    change (schemeULiftCarrierEquiv X ((schemeULiftCarrierEquiv X).symm (ULift.up x))).down = x
    rw [(schemeULiftCarrierEquiv X).apply_symm_apply]
  continuous_toFun := by
    change Continuous (fun x : ULift.{u + 1} ↥X => x.down)
    exact Homeomorph.ulift.continuous
  continuous_invFun := by
    change Continuous (fun x : ↥X => ULift.up x)
    exact Homeomorph.ulift.symm.continuous

/-- The universe lift of a morphism acts on points via the canonical homeomorphisms. -/
@[blueprint "scheme_universe_lift_map_base"]
theorem schemeULiftMap_base_apply {X S : Scheme.{u}} (f : X ⟶ S) (x : ↥(schemeULift X)) :
    schemeULiftHomeomorph S ((schemeULiftMap f).base x) =
      f.base (schemeULiftHomeomorph X x) := by
  let y : ULift.{u + 1} ↥X := ULift.up (ULift.down (cast (schemeULift_carrier_type X) x))
  have hx : x = cast (schemeULift_carrier_type X).symm y := by
    dsimp only [y]
    rw [ULift.up_down]
    exact (cast_cast_symm (schemeULift_carrier_type X) x).symm
  rw [hx, schemeULiftMap_base_apply_cast f y]
  change (cast (schemeULift_carrier_type S)
      (cast (schemeULift_carrier_type S).symm (ULift.up (f.base (ULift.down y))))).down = _
  rw [cast_cast_symm]
  rfl

private lemma schemeULift_affineOpen_preimage {X : Scheme.{u}} {U : X.Opens}
    (hU : IsAffineOpen U) :
    IsAffineOpen ((schemeULiftHomeomorph X).opensCongr.symm U) := by
  let oldOpen : (schemeULift X).Opens := (uliftOpensEquiv ↥X).inverse.obj U
  have hmem : ∀ x : ULift.{u + 1} ↥X,
      x ∈ (uliftOpensEquiv ↥X).inverse.obj U ↔ x.down ∈ U := by
    intro x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      exact ⟨x.down, hx, rfl⟩
  have hmemL : ∀ x : ↥(schemeULift X),
      x ∈ (schemeULiftHomeomorph X).opensCongr.symm U ↔
        schemeULiftHomeomorph X x ∈ U := by
    intro x
    rw [Homeomorph.opensCongr_symm]
    change x ∈ TopologicalSpace.Opens.comap
      (schemeULiftHomeomorph X).toContinuousMap U ↔ _
    exact Iff.rfl
  have hmemOld : ∀ x : ↥(schemeULift X),
      x ∈ oldOpen ↔ schemeULiftHomeomorph X x ∈ U := by
    intro x
    dsimp only [oldOpen]
    exact hmem (show ULift.{u + 1} ↥X from x)
  have hEq : (schemeULiftHomeomorph X).opensCongr.symm U = oldOpen := by
    ext x
    exact (hmemL x).trans (hmemOld x).symm
  rw [hEq]
  let e1 : X.toLocallyRingedSpace.restrict U.isOpenEmbedding ≅
      Spec.locallyRingedSpaceObj Γ(X, U) :=
    Scheme.forgetToLocallyRingedSpace.mapIso hU.isoSpec
  let e2 : (X.toLocallyRingedSpace.restrict U.isOpenEmbedding).ulift.{u + 1} ≅
      (Spec.locallyRingedSpaceObj Γ(X, U)).ulift.{u + 1} :=
    ⟨LocallyRingedSpace.uliftMap.{u + 1} e1.hom, LocallyRingedSpace.uliftMap.{u + 1} e1.inv,
      (LocallyRingedSpace.uliftMap_comp _ _).symm.trans
        ((congrArg LocallyRingedSpace.uliftMap.{u + 1} (Iso.hom_inv_id e1)).trans
          LocallyRingedSpace.uliftMap_id),
      (LocallyRingedSpace.uliftMap_comp _ _).symm.trans
        ((congrArg LocallyRingedSpace.uliftMap.{u + 1} (Iso.inv_hom_id e1)).trans
          LocallyRingedSpace.uliftMap_id)⟩
  have hEq' : (locallyRingedSpaceULift X.toLocallyRingedSpace).restrict
        ((uliftOpensEquiv ↥X.toLocallyRingedSpace).inverse.obj U).isOpenEmbedding =
      (X.toLocallyRingedSpace.ulift.{u + 1}).restrict
        ((uliftOpensEquiv ↥X.toLocallyRingedSpace).inverse.obj U).isOpenEmbedding := by
    congr
    all_goals exact locallyRingedSpaceULift_eq_ulift _
  let e := (eqToIso hEq').trans ((uliftRestrictIso X.toLocallyRingedSpace U).symm.trans
    (e2.trans (uliftSpecIso Γ(X, U))))
  let g : Scheme.Opens.toScheme (X := schemeULift X) oldOpen ≅
      Spec (CommRingCat.uliftFunctor.{u + 1}.obj Γ(X, U)) :=
    Scheme.forgetToLocallyRingedSpace.preimageIso e
  exact IsAffine.of_isIso g.hom

/-- The open transported by the inverse equivalence of opens is affine
whenever the original open is affine. -/
theorem isAffineOpen_uliftOpensEquiv_inverse {X : Scheme.{u}} {U : X.Opens}
    (hU : IsAffineOpen U) {V : (schemeULift X).Opens}
    (hV : HEq V ((uliftOpensEquiv ↥X).inverse.obj U)) : IsAffineOpen V := by
  have he : (uliftOpensEquiv ↥X).inverse.obj U =
      (schemeULiftHomeomorph X).opensCongr.symm U := by
    rw [Homeomorph.opensCongr_symm]
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · exact fun h => ⟨x.down, h, rfl⟩
  rw [eq_of_heq hV, he]
  exact schemeULift_affineOpen_preimage hU

/-- Quasi-compactness of a morphism of schemes survives the universe lift. -/
@[blueprint "quasi_compact_schemeULiftMap"]
theorem quasiCompact_schemeULiftMap {X S : Scheme.{u}} (f : X ⟶ S) [QuasiCompact f] :
    QuasiCompact (schemeULiftMap f) := by
  classical
  let eX : (schemeULift X) ≃ₜ X := schemeULiftHomeomorph X
  let eS : (schemeULift S) ≃ₜ S := schemeULiftHomeomorph S
  have hbase : ∀ x : ↥(schemeULift X), eS ((schemeULiftMap f).base x) = f.base (eX x) :=
    schemeULiftMap_base_apply f
  refine ⟨fun U hU hUc => ?_⟩
  have himg : eX '' ((schemeULiftMap f) ⁻¹' U) = f ⁻¹' (eS '' U) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hx' : (schemeULiftMap f).base x ∈ U := hx
      refine ⟨(schemeULiftMap f).base x, hx', ?_⟩
      exact hbase x
    · rintro ⟨z, hz, hzy⟩
      refine ⟨eX.symm y, ?_, eX.apply_symm_apply y⟩
      have hz' : eS z = f.base y := by
        rw [hzy]
      have hbase' := hbase (eX.symm y)
      rw [eX.apply_symm_apply] at hbase'
      change (schemeULiftMap f).base (eX.symm y) ∈ U
      have hEq : (schemeULiftMap f).base (eX.symm y) = z :=
        eS.injective (hbase'.trans hz'.symm)
      rwa [hEq]
  have hcomp : IsCompact (eS '' U) := eS.isCompact_image.mpr hUc
  have hopen : IsOpen (eS '' U) := eS.isOpen_image.mpr hU
  have hpre : IsCompact (f ⁻¹' (eS '' U)) := by
    simpa using f.isCompact_preimage (U := ⟨eS '' U, hopen⟩) hcomp
  rw [← himg] at hpre
  exact eX.isCompact_image.mp hpre

private lemma mem_homeomorph_opensCongr_symm {α β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] (e : α ≃ₜ β) (U : TopologicalSpace.Opens β) (x : α) :
    x ∈ e.opensCongr.symm U ↔ e x ∈ U := by
  rw [Homeomorph.opensCongr_symm]
  change x ∈ TopologicalSpace.Opens.comap e.toContinuousMap U ↔ _
  exact Iff.rfl

/-- Quasi-separatedness of a morphism of schemes survives the universe lift. -/
@[blueprint "quasi_separated_schemeULiftMap"]
theorem quasiSeparated_schemeULiftMap {X S : Scheme.{u}} (f : X ⟶ S) [QuasiSeparated f] :
    QuasiSeparated (schemeULiftMap f) := by
  classical
  let eX : (schemeULift X) ≃ₜ X := schemeULiftHomeomorph X
  let eS : (schemeULift S) ≃ₜ S := schemeULiftHomeomorph S
  have hbase : ∀ x : ↥(schemeULift X), eS ((schemeULiftMap f).base x) = f.base (eX x) :=
    schemeULiftMap_base_apply f
  let U : S.affineOpens → (schemeULift S).affineOpens := fun V =>
    ⟨eS.opensCongr.symm V.1, schemeULift_affineOpen_preimage V.2⟩
  have hU : ⨆ V : S.affineOpens, (U V : (schemeULift S).Opens) = ⊤ := by
    refine le_antisymm le_top ?_
    intro x _
    have hmem : eS x ∈ (⨆ V : S.affineOpens, (V.1 : S.Opens) : S.Opens) := by
      rw [iSup_affineOpens_eq_top S]
      trivial
    simp only [Opens.mem_iSup] at hmem
    obtain ⟨V, hV⟩ := hmem
    have hxU : x ∈ (U V : (schemeULift S).Opens) := by
      change x ∈ eS.opensCongr.symm V.1
      exact (mem_homeomorph_opensCongr_symm eS V.1 x).mpr hV
    simp only [Opens.mem_iSup]
    exact ⟨V, hxU⟩
  rw [AlgebraicGeometry.HasAffineProperty.iff_of_iSup_eq_top
    (P := @AlgebraicGeometry.QuasiSeparated.{u + 1})
    (Q := AlgebraicGeometry.quasiSeparatedSpaceAffineTarget.{u + 1})
    (f := schemeULiftMap f) (U := U) hU]
  intro V
  change QuasiSeparatedSpace (((schemeULiftMap f) ⁻¹ᵁ (U V : (schemeULift S).Opens)).toScheme)
  haveI : QuasiSeparatedSpace (V.1.toScheme) := inferInstance
  haveI : QuasiSeparatedSpace ((f ⁻¹ᵁ V.1).toScheme) := by
    exact quasiSeparatedSpace_of_quasiSeparated (f ∣_ V.1)
  have hpre : (schemeULiftMap f) ⁻¹ᵁ (U V : (schemeULift S).Opens) =
      eX.opensCongr.symm (f ⁻¹ᵁ V.1) := by
    ext x
    constructor
    · intro hx
      change (schemeULiftMap f).base x ∈ (U V : (schemeULift S).Opens) at hx
      change (schemeULiftMap f).base x ∈ eS.opensCongr.symm V.1 at hx
      have hx' : eS ((schemeULiftMap f).base x) ∈ V.1 :=
        (mem_homeomorph_opensCongr_symm eS V.1 _).mp hx
      rw [hbase x] at hx'
      change x ∈ eX.opensCongr.symm (f ⁻¹ᵁ V.1)
      exact (mem_homeomorph_opensCongr_symm eX (f ⁻¹ᵁ V.1) x).mpr hx'
    · intro hx
      change x ∈ eX.opensCongr.symm (f ⁻¹ᵁ V.1) at hx
      have hx' : f.base (eX x) ∈ V.1 :=
        (mem_homeomorph_opensCongr_symm eX (f ⁻¹ᵁ V.1) x).mp hx
      change (schemeULiftMap f).base x ∈ (U V : (schemeULift S).Opens)
      change (schemeULiftMap f).base x ∈ eS.opensCongr.symm V.1
      exact (mem_homeomorph_opensCongr_symm eS V.1 _).mpr
        (by rw [hbase x]; exact hx')
  let eSub : (((schemeULiftMap f) ⁻¹ᵁ (U V : (schemeULift S).Opens)).toScheme) ≃ₜ
      ((f ⁻¹ᵁ V.1).toScheme) :=
    eX.subtype (p := fun x => x ∈ ((schemeULiftMap f) ⁻¹ᵁ (U V : (schemeULift S).Opens) :
      Set (schemeULift X))) (q := fun y => y ∈ (f ⁻¹ᵁ V.1 : Set X)) (by
        intro x
        rw [hpre]
        exact mem_homeomorph_opensCongr_symm eX (f ⁻¹ᵁ V.1) x)
  exact (quasiSeparatedSpace_congr eSub).mpr inferInstance

end HodgeAtoms.SchemeEtaleZariski
