module

/-
The affine-gluing statement for relative algebraic Kähler differentials.
The local comparisons are indexed by every affine refinement of the cover,
so an affine open in an overlap has one comparison, shared by both charts.
-/

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Analysis.Complex.Basic
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Quasicoherent
import all TauCeti.AlgebraicGeometry.Modules.Differentials.Basic
import all TauCeti.AlgebraicGeometry.Modules.GlobalSections

public section

open CategoryTheory Opposite AlgebraicGeometry

private theorem affine_gluing_vanishes (Y : Scheme)
    (f : Y ⟶ Spec (CommRingCat.of ℂ))
    [Y.Over (Spec (CommRingCat.of ℂ))]
    (hf : Y ↘ Spec (CommRingCat.of ℂ) = f)
    (M : Y.Modules) (d : M.Derivation ℂ)
    {X : (Spec (CommRingCat.of ℂ)).Opensᵒᵖ}
    (a : (Spec (CommRingCat.of ℂ)).presheaf.obj X) :
    d.d (f.c.app X a) = 0 := by
  obtain ⟨X⟩ := X
  by_cases hX : (X : Set (Spec (CommRingCat.of ℂ))).Nonempty
  · have hXtop : X = ⊤ := by
      obtain ⟨x, hx⟩ := hX
      ext y
      simp only [TopologicalSpace.Opens.coe_top, Set.mem_univ, iff_true]
      rwa [Subsingleton.elim y x]
    subst hXtop
    have ha : f.c.app (op ⊤) a =
        (Y.baseRingToStructurePresheaf ℂ).app (op (f ⁻¹ᵁ ⊤))
          ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom a) := by
      rw [Scheme.baseRingToStructurePresheaf_app_eq_appLE, hf]
      change _ = (f.appLE ⊤ (f ⁻¹ᵁ ⊤) _)
        ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv
          ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom a))
      rw [Iso.hom_inv_id_apply, Scheme.Hom.appLE_eq_app]
    rw [ha]
    exact d.d_app _
  · have hXbot : X = ⊥ := by
      ext y
      simp only [TopologicalSpace.Opens.coe_bot, Set.mem_empty_iff_false, iff_false]
      exact fun hy ↦ hX ⟨y, hy⟩
    subst hXbot
    have ha : a = 0 := Subsingleton.elim _ _
    simp only [ha, map_zero]

/-- The affine relative differential modules and their universal derivations
are the affine sections of a sheaf of `𝒪_Y`-modules with a relative derivation.
The second equation requires the comparisons to intertwine every affine
restriction with the canonical map of Kähler differentials; in particular
it applies to the localization restrictions on principal affine opens.

The sheaf, derivation, and affine comparisons are the existing canonical
relative differentials. Their compatibility with restrictions follows from
the naturality of the canonical sheafification unit. -/
@[blueprint "ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.cotangent_sheaf_cohomology.euler_and_conormal_sequences.kahler_differentials.affine_gluing"]
theorem affine_gluing (Y : Scheme) (f : Y ⟶ Spec (CommRingCat.of ℂ))
    {ι : Type*} (U : ι → Y.affineOpens)
    (hcover : (⨆ i, (U i : Y.Opens)) = ⊤) :
    let α := fun V : Y.Opens ↦
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ f.appLE ⊤ V (by simp)
    ∃ (M : Y.Modules)
      (d : PresheafOfModulesOfCommRing.Derivation M.val f.c)
      (e : ∀ V : {V : Y.affineOpens // ∃ i, (V : Y.Opens) ≤ U i},
        M.val.obj (op (V.val : Y.Opens)) ≅
          CommRingCat.KaehlerDifferential (α (V.val : Y.Opens))),
      (∀ (V : {V : Y.affineOpens // ∃ i, (V : Y.Opens) ≤ U i})
        (a : Γ(Y, (V.val : Y.Opens))),
        (e V).hom.hom (d.d (X := op (V.val : Y.Opens)) a) =
          CommRingCat.KaehlerDifferential.d a) ∧
      (∀ (V W : {V : Y.affineOpens // ∃ i, (V : Y.Opens) ≤ U i})
        (h : (W.val : Y.Opens) ≤ (V.val : Y.Opens))
        (m : M.val.obj (op (V.val : Y.Opens))),
        (e W).hom.hom ((M.val.map (homOfLE h).op).hom m) =
          (CommRingCat.KaehlerDifferential.map
            (f := α (V.val : Y.Opens)) (f' := α (W.val : Y.Opens))
            (g := 𝟙 (CommRingCat.of ℂ))
            (g' := Y.presheaf.map (homOfLE h).op)
            (by simp only [α, Category.id_comp, Category.assoc, Scheme.Hom.appLE_map])).hom
            ((e V).hom.hom m)) := by
  intro α
  have _ := hcover
  let : Y.Over (Spec (CommRingCat.of ℂ)) := ⟨f⟩
  let M := Y.relativeDifferentials ℂ
  let P := Y.presheafRelativeDifferentials ℂ
  let u : P ⟶ M.val :=
    (PresheafOfModules.sheafificationAdjunction (𝟙 Y.ringCatSheaf.obj)).unit.app P
  let e (V : Y.affineOpens) : M.val.obj (op (V : Y.Opens)) ≅
      CommRingCat.KaehlerDifferential ((Y.baseRingToStructurePresheaf ℂ).app
        (op (V : Y.Opens))) :=
    (TauCeti.AlgebraicGeometry.relativeDifferentialsSectionsEquiv ℂ Y V).toModuleIso.symm
  have hu (V : Y.affineOpens) : (e V).inv = u.app (op (V : Y.Opens)) := by
    apply CommRingCat.KaehlerDifferential.ext
    intro a
    exact TauCeti.AlgebraicGeometry.relativeDifferentialsSectionsEquiv_D ℂ Y V a
  let d0 := Y.universalDerivation ℂ
  refine ⟨M, {
    d := d0.d
    d_mul := d0.d_mul
    d_map := d0.d_map
    d_app := affine_gluing_vanishes Y f rfl M d0 }, fun V ↦ e V.val, ?_, ?_⟩
  · intro V a
    have hd := TauCeti.AlgebraicGeometry.relativeDifferentialsSectionsEquiv_D ℂ Y V.val a
    exact (LinearEquiv.symm_apply_eq _).mpr hd.symm
  · intro V W h m
    have hn := PresheafOfModules.naturality_apply u (homOfLE h).op
      ((e V.val).hom.hom m)
    rw [← hu V.val, ← hu W.val] at hn
    change (e W.val).inv.hom
        ((P.map (homOfLE h).op).hom ((e V.val).hom.hom m)) =
      (M.val.map (homOfLE h).op).hom
        ((e V.val).inv.hom ((e V.val).hom.hom m)) at hn
    have hvm : (e V.val).inv.hom ((e V.val).hom.hom m) = m :=
      (e V.val).hom_inv_id_apply m
    rw [hvm] at hn
    have hn' := congrArg (fun x ↦ (e W.val).hom.hom x) hn
    have hwm : (e W.val).hom.hom ((e W.val).inv.hom
        ((P.map (homOfLE h).op).hom ((e V.val).hom.hom m))) =
        (P.map (homOfLE h).op).hom ((e V.val).hom.hom m) :=
      (e W.val).inv_hom_id_apply _
    rw [hwm] at hn'
    exact hn'.symm
