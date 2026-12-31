module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.exceptional_divisor_bundle.smooth_center_normal_cone.conormal_sheaf.kernel_unit_form
import Mathlib.Logic.Equiv.PartialEquiv

@[expose] public section

open CategoryTheory AlgebraicGeometry
open scoped AlgebraicGeometry
universe u

/-- For a closed immersion over `Spec R`, the map from the conormal sheaf to the pulled-back
Kähler differential sheaf is adjoint to the map on the ideal sheaf induced by restricting the
universal derivation. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.closed_immersion_submanifold.adapted_coordinates.conormal_sequence.conormal_to_pullback_differentials_map.adjoint_map_exists_unique"]
theorem conormalToPullbackDifferentialsAdjointMapExistsUnique
    {R : Type u} [CommRing R] (W Y : Scheme.{u})
    (pY : Y ⟶ Spec (CommRingCat.of R))
    (i : W ⟶ Y) [IsClosedImmersion i] :
    let I : Y.Modules :=
      Limits.kernel ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app
        (SheafOfModules.unit Y.ringCatSheaf))
    ∃! ψ : I ⟶ (Scheme.Modules.pushforward i).obj
        ((Scheme.Modules.pullback i).obj
          (letI : Y.Over (Spec (CommRingCat.of R)) := ⟨pY⟩; Y.relativeDifferentials R)),
      ∀ (U : Y.Opens) (s : Γ(I, U)),
        ψ.app U s =
          (((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app
            (letI : Y.Over (Spec (CommRingCat.of R)) := ⟨pY⟩; Y.relativeDifferentials R)).app U)
            ((letI : Y.Over (Spec (CommRingCat.of R)) := ⟨pY⟩; Y.universalDerivation R).d
              (((Limits.kernel.ι ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app
                (SheafOfModules.unit Y.ringCatSheaf))).app U) s)) := by
  intro I
  set Ω := (letI : Y.Over (Spec (CommRingCat.of R)) := ⟨pY⟩; Y.relativeDifferentials R) with hΩ
  set D := (letI : Y.Over (Spec (CommRingCat.of R)) := ⟨pY⟩; Y.universalDerivation R) with hD
  set η := (Scheme.Modules.pullbackPushforwardAdjunction i).unit.app Ω with hη
  set ι := Limits.kernel.ι ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app
                (SheafOfModules.unit Y.ringCatSheaf)) with hι
  let N := (Scheme.Modules.pushforward i).obj ((Scheme.Modules.pullback i).obj Ω)
  let f : ∀ U : Y.Opens, Γ(I, U) →+ Γ((Scheme.Modules.pushforward i).obj
        ((Scheme.Modules.pullback i).obj Ω), U) := fun U =>
    (η.app U).hom.comp ((D.d (X := Opposite.op U)).comp (ι.app U).hom)
  have hnat : ∀ {U V : Y.Opens} (j : U ⟶ V) (s : Γ(I, V)),
      f U (I.presheaf.map j.op s) = N.presheaf.map j.op (f V s) := by
    intro U V j s
    have h1 : ι.app U (I.presheaf.map j.op s) = Y.presheaf.map j.op (ι.app V s) :=
      (ConcreteCategory.congr_hom (ι.mapPresheaf.naturality j.op) s).symm.symm
    have h2 : D.d (Y.presheaf.map j.op (ι.app V s)) = Ω.presheaf.map j.op (D.d (ι.app V s)) :=
      D.d_map j.op _
    have h3 : η.app U (Ω.presheaf.map j.op (D.d (ι.app V s))) =
        N.presheaf.map j.op (η.app V (D.d (ι.app V s))) :=
      (ConcreteCategory.congr_hom (η.mapPresheaf.naturality j.op) _).symm.symm
    show (η.app U).hom (D.d (X := Opposite.op U) ((ι.app U).hom (I.presheaf.map j.op s))) =
      N.presheaf.map j.op ((η.app V).hom (D.d (X := Opposite.op V) ((ι.app V).hom s)))
    rw [h1, h2]
    exact h3
  have hkill : ∀ (U : Y.Opens) (s : Γ(I, U)) (n : Γ(N, U)), (id (α := Γ(Y, U)) (ι.app U s)) • n = 0 := by
    intro U s n
    have hc : ι.app U ≫ ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app
        (SheafOfModules.unit Y.ringCatSheaf)).app U = 0 := by
      rw [← Scheme.Modules.Hom.comp_app, Limits.kernel.condition]
      rfl
    have h0 : (i.toRingCatSheafHom).hom.app (Opposite.op U) (id (α := Γ(Y, U)) (ι.app U s)) = 0 := by
      let u := SheafOfModules.unitToPushforwardObjUnit.{u} i.toRingCatSheafHom
      let g := ((Scheme.Modules.pullbackPushforwardAdjunction i).homEquiv
        (SheafOfModules.unit Y.ringCatSheaf) (SheafOfModules.unit W.ringCatSheaf)).symm u
      have key : u = ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app
            (SheafOfModules.unit Y.ringCatSheaf)) ≫ (Scheme.Modules.pushforward i).map g := by
        exact (Equiv.apply_symm_apply _ u).symm.trans
          (Adjunction.homEquiv_unit (Scheme.Modules.pullbackPushforwardAdjunction i) _ _ g)
      have h0x : (((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app
          (SheafOfModules.unit Y.ringCatSheaf)).app U) (ι.app U s) = 0 := by
        have := ConcreteCategory.congr_hom hc s
        simpa using this
      have e1 : (i.toRingCatSheafHom).hom.app (Opposite.op U) (id (α := Γ(Y, U)) (ι.app U s)) =
          ((Scheme.Modules.pushforward i).map g).app U
            ((((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app
              (SheafOfModules.unit Y.ringCatSheaf)).app U) (ι.app U s)) := by
        change (u.val.app (Opposite.op U)).hom (ι.app U s) = _
        rw [key]; rfl
      rw [e1, h0x, map_zero]
      rfl
    change (show Γ(W, i ⁻¹ᵁ U) from
      ((i.toRingCatSheafHom).hom.app (Opposite.op U) (id (α := Γ(Y, U)) (ι.app U s)))) •
      (show Γ((Scheme.Modules.pullback i).obj Ω, i ⁻¹ᵁ U) from n) = 0
    rw [h0]
    exact zero_smul _ _
  have hlin : ∀ (U : Y.Opens) (r : Γ(Y, U)) (s : Γ(I, U)), f U (r • s) = r • f U s := by
    intro U r s
    have e1 : ι.app U (r • s) = r • ι.app U s := Scheme.Modules.Hom.app_smul ι r s
    have e2 := D.d_mul (X := Opposite.op U) r (ι.app U s)
    have e4 := congrArg (η.app U).hom e2
    have e3 : (η.app U).hom (D.d (X := Opposite.op U) (ι.app U (r • s))) =
        r • (η.app U).hom (D.d (X := Opposite.op U) (ι.app U s)) := by
      rw [e1]
      refine Eq.trans e4 ?_
      refine (AddMonoidHom.map_add _ _ _).trans ?_
      erw [Scheme.Modules.Hom.app_smul, Scheme.Modules.Hom.app_smul]
      have hk := hkill U s ((η.app U).hom (D.d (X := Opposite.op U) r))
      erw [hk, add_zero]
    exact e3
  let φ : I.presheaf ⟶ N.presheaf :=
    { app := fun U => AddCommGrpCat.ofHom (f U.unop)
      naturality := fun {U V} j => by
        ext s
        exact hnat j.unop s }
  let ψ : I ⟶ N := ⟨PresheafOfModules.homMk φ (fun U r s => hlin U.unop r s)⟩
  refine ⟨ψ, fun U s => rfl, ?_⟩
  intro ψ' hψ'
  refine Scheme.Modules.hom_ext _ _ (fun U => ?_)
  ext s
  exact hψ' U s

/-- The O_W-linear conormal-to-differentials map over any commutative base ring, obtained by
adjunction from restricting the
universal derivation to the ideal sheaf (taken as the kernel of the adjunction unit, identified
with `Scheme.Hom.conormal i` by `HodgeAtoms.conormalSheafKernelUnitIso`). -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.closed_immersion_submanifold.adapted_coordinates.conormal_sequence.conormal_to_pullback_differentials_map"]
noncomputable def conormalToPullbackDifferentialsMap
    {R : Type u} [CommRing R] (W Y : Scheme.{u})
    (pY : Y ⟶ Spec (CommRingCat.of R))
    (i : W ⟶ Y) [IsClosedImmersion i] :
    Quiver.Hom (V := W.Modules) i.conormal.obj
      ((Scheme.Modules.pullback i).obj
        (letI : Y.Over (Spec (CommRingCat.of R)) := ⟨pY⟩; Y.relativeDifferentials R)) := by
  let I : Y.Modules :=
    Limits.kernel ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app
      (SheafOfModules.unit Y.ringCatSheaf))
  exact (HodgeAtoms.conormalSheafKernelUnitIso i).hom ≫
    ((Scheme.Modules.pullbackPushforwardAdjunction i).homEquiv I
      ((Scheme.Modules.pullback i).obj
        (letI : Y.Over (Spec (CommRingCat.of R)) := ⟨pY⟩; Y.relativeDifferentials R))).symm
    (Classical.choose (ExistsUnique.exists
      (conormalToPullbackDifferentialsAdjointMapExistsUnique
        W Y pY i)))

end
