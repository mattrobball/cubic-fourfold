module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stable_map_slice_pseudofunctor
public import Hironaka.Scheme.ProjectiveBundle.Defs
public import TauCeti.AlgebraicGeometry.Curves.StableReduction.DVRExtension.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.forget_one_stabilization
import HodgeAtoms.Nodes.«def».stack_layer.marked_map_slice_pseudofunctor.api
import HodgeAtoms.Nodes.«def».stack_layer.stable_map_object_property.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.exceptional_divisor_bundle.projective_bundle_base_change
import Hironaka.Scheme.ProjectiveBundle.Proper
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.projective_composition.closed_immersion_projective
import HodgeAtoms.Nodes.«def».stack_layer.is_stable_map.genus_zero_iff
import HodgeAtoms.Nodes.«def».stack_layer.is_stable_map.normalization_point_finite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.auxiliary_marks_stabilize.stable_extension_with_markings

public section

open AlgebraicGeometry CategoryTheory Opposite Limits
open TauCeti.AlgebraicGeometry
open scoped Bicategory

namespace HodgeAtoms.Stack

/-- **Stabilizing a prestable extension by auxiliary markings.** Let `sY : Y ⟶ S` be a separated,
projective morphism
of schemes, `R` a discrete valuation ring with fraction field `K`, and `sR : Spec R ⟶ S`. Let `ζ`
be a genus-zero `n`-marked prestable map to `Y` over `Spec R` whose restriction to `Spec K` is
isomorphic to the (underlying marked map of the) stable map `ξ` over `Spec K`. Then after a
finite separable extension `K'/K` with a chosen place `R'` above `R` there is a stable map `ξ'`
over `Spec R'` whose restriction to `Spec K'` is isomorphic to the restriction of `ξ`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.auxiliary_marks_stabilize"]
theorem auxiliaryMarks_stabilize {S Y : Scheme.{0}} (sY : Y ⟶ S)
    [IsSeparated sY] [IsGrothendieckProjective sY] (n : ℕ)
    (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (K : Type) [Field K] [Algebra R K] [IsFractionRing R K] (sR : Spec (.of R) ⟶ S) :
    let j := Spec.map (CommRingCat.ofHom (algebraMap R K))
    let sK := j ≫ sR
    let G := markedMapSlicePseudofunctor sY n
    let F := stableMapSlicePseudofunctor sY n
    let jj : Over.mk sK ⟶ Over.mk sR := Over.homMk j rfl
    ∀ (ζ : G.obj (.mk (op (Over.mk sR)))) (ξ : F.obj (.mk (op (Over.mk sK)))),
      Nonempty ((G.map jj.op.toLoc).toFunctor.obj ζ ≅ ξ.obj) →
      ∃ E : TauCeti.FiniteDVRExtension R K,
        let r := Spec.map (CommRingCat.ofHom (algebraMap R E.localRing))
        let j' := Spec.map (CommRingCat.ofHom (algebraMap E.localRing E.extensionField))
        let k := Spec.map (CommRingCat.ofHom (algebraMap K E.extensionField))
        let sR' := r ≫ sR
        let sK' := k ≫ sK
        let a : Over.mk sK' ⟶ Over.mk sK := Over.homMk k rfl
        let b : Over.mk sK' ⟶ Over.mk sR' := Over.homMk j' (by
          dsimp [sK', sK, sR', k, j, j', r]
          simp only [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
            ← IsScalarTower.algebraMap_eq])
        ∃ ξ' : F.obj (.mk (op (Over.mk sR'))),
          Nonempty ((F.map b.op.toLoc).toFunctor.obj ξ' ≅
            (F.map a.op.toLoc).toFunctor.obj ξ) := by
  dsimp only
  intro ζ ξ hζ
  obtain ⟨e⟩ := hζ
  have hζp : GenusZero ζ.of.obj.curve.toBase := ζ.of.property
  have hξp : ξ.obj.of.obj.IsStableMap := stableMapObjectProperty_prop_iff.mp ξ.property
  have ep : (((markedMapSlicePseudofunctor sY n).map
        (Over.homMk (Spec.map (CommRingCat.ofHom (algebraMap R K))) rfl).op.toLoc).toFunctor.obj
        ζ).of.obj ≅ ξ.obj.of.obj :=
    ⟨e.hom.iso.hom.hom, e.hom.iso.inv.hom,
      by rw [← ObjectProperty.FullSubcategory.comp_hom, e.hom.iso.hom_inv_id,
        ObjectProperty.FullSubcategory.id_hom],
      by rw [← ObjectProperty.FullSubcategory.comp_hom, e.hom.iso.inv_hom_id,
        ObjectProperty.FullSubcategory.id_hom]⟩
  -- The commutativity isomorphism of pullbacks, and its two components.
  let commIso : ∀ {X Y Z : Scheme.{0}} (f : X ⟶ Z) (g : Y ⟶ Z),
      pullback f g ≅ pullback g f := by
    intro X Y Z f g
    exact ⟨pullback.lift (pullback.snd f g) (pullback.fst f g) (pullback.condition).symm,
      pullback.lift (pullback.snd g f) (pullback.fst g f) (pullback.condition).symm,
      by ext <;> simp, by ext <;> simp⟩
  have comm_fst : ∀ {X Y Z : Scheme.{0}} (f : X ⟶ Z) (g : Y ⟶ Z),
      (commIso f g).hom ≫ pullback.fst g f = pullback.snd f g :=
    fun f g => pullback.lift_fst _ _ _
  have comm_snd : ∀ {X Y Z : Scheme.{0}} (f : X ⟶ Z) (g : Y ⟶ Z),
      (commIso f g).hom ≫ pullback.snd g f = pullback.fst f g :=
    fun f g => pullback.lift_snd _ _ _
  -- Projectivity is stable under base change.
  have projBC : ∀ {V B T : Scheme.{0}} {f : V ⟶ B} [IsGrothendieckProjective f] (t : T ⟶ B),
      IsGrothendieckProjective (pullback.snd f t) := by
    intro V B T f hf t
    obtain ⟨E, hE, hEf, i, hi, hif⟩ :=
      IsGrothendieckProjective.exists_isClosedImmersion (f := f)
    letI := hE
    obtain ⟨hG, e, he⟩ := projective_bundle_base_change t E
      ((Scheme.Modules.pullback t).obj E) (Iso.refl _)
    letI := hG
    let hinv : e.inv ≫ ((Scheme.Modules.pullback t).obj E).projectiveBundleπ =
        pullback.snd E.projectiveBundleπ t := by
      rw [← he, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    rw [← hif]
    refine ⟨(Scheme.Modules.pullback t).obj E, hG, inferInstance, ?_, ?_, ?_⟩
    · exact (commIso (i ≫ E.projectiveBundleπ) t).hom ≫
        pullback.mapSnd t E.projectiveBundleπ (i ≫ E.projectiveBundleπ) i rfl ≫
        (commIso t E.projectiveBundleπ).hom ≫ e.inv
    · haveI : IsIso (commIso (i ≫ E.projectiveBundleπ) t).hom := Iso.isIso_hom _
      haveI : IsIso (commIso t E.projectiveBundleπ).hom := Iso.isIso_hom _
      infer_instance
    · simp only [Category.assoc, hinv, comm_snd, pullback.mapSnd_fst, comm_fst]
  -- Surjectivity helpers.
  have hsurjIso : ∀ {X Y : Scheme.{0}} (e : X ≅ Y), Function.Surjective e.hom := by
    intro X Y e y
    refine ⟨e.inv y, ?_⟩
    have h := congrFun (congrArg (fun f : Y ⟶ Y => (⇑f)) e.inv_hom_id) y
    simpa using h
  have hsurjPIso : ∀ {V B : Scheme.{0}} {q : V ⟶ B} {mm : ℕ} {F G : PrestableMap q mm}
      (e : F ≅ G), Function.Surjective e.hom.curve.hom ∧ Function.Surjective e.inv.curve.hom := by
    intro V B q mm F G e
    have key : ∀ {A A' : PrestableMap q mm} (φ : A ⟶ A') (ψ : A' ⟶ A),
        ψ ≫ φ = 𝟙 A' → Function.Surjective φ.curve.hom := by
      intro A A' φ ψ h y
      refine ⟨ψ.curve.hom y, ?_⟩
      have hh := congrArg (fun f : A' ⟶ A' => f.curve.hom) h
      simp only [PrestableMap.comp_curve, PointedPrestableFamily.comp_hom, PrestableMap.id_curve,
        PointedPrestableFamily.id_hom] at hh
      have := congrFun (congrArg (fun f : A'.curve.total ⟶ A'.curve.total => (⇑f)) hh) y
      simpa using this
    exact ⟨key e.hom e.inv e.inv_hom_id, key e.inv e.hom e.hom_inv_id⟩
  have range_iso : ∀ {V B : Scheme.{0}} {q : V ⟶ B} {mm : ℕ} {F G : PrestableMap q mm}
      (e : F ≅ G), Set.range F.map = Set.range G.map := by
    intro V B q mm F G e
    have h2 : ∀ x : F.curve.total,
        G.map (e.hom.curve.hom x) = F.map x := by
      intro x
      have h := congrFun (congrArg
        (fun f : F.curve.total ⟶ V => (⇑f)) e.hom.hom_comp_map) x
      exact h
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨e.hom.curve.hom x, h2 x⟩
    · rintro ⟨z, rfl⟩
      obtain ⟨x, hx⟩ := (hsurjPIso e).1 z
      exact ⟨x, by rw [← h2 x, hx]⟩
    -- Reindexing and pullback commutation isomorphisms.
  have reindex_zero : ∀ {V B : Scheme.{0}} {q : V ⟶ B} {mm : ℕ} (F : PrestableMap q mm),
      Nonempty ((F.reindex (Fin.castAddEmb 0)) ≅ F) := by
    intro V B q mm F
    have he : (Iso.refl ((F.reindex (Fin.castAddEmb 0)).curve.total)).hom ≫ F.curve.toBase =
        (F.reindex (Fin.castAddEmb 0)).curve.toBase :=
      (Category.id_comp _).trans rfl
    have hm : ∀ i, (F.reindex (Fin.castAddEmb 0)).curve.marking i ≫
        (Iso.refl ((F.reindex (Fin.castAddEmb 0)).curve.total)).hom = F.curve.marking i := by
      intro i
      have hi : Fin.castAddEmb 0 i = i := Fin.ext rfl
      show F.curve.marking (Fin.castAddEmb 0 i) ≫ 𝟙 F.curve.total = F.curve.marking i
      rw [hi, Category.comp_id]
    refine ⟨PrestableMap.isoMk (PointedPrestableFamily.isoMk (Iso.refl _) he hm) ?_⟩
    erw [PointedPrestableFamily.isoMk_hom_hom]
    exact Category.id_comp _
  have postcomp_reindex : ∀ {V W B : Scheme.{0}} {q : V ⟶ B} {r : W ⟶ B} {mm mm' : ℕ}
      (F : PrestableMap q mm) (h : V ⟶ W) (hh : h ≫ r = q) (e : Fin mm' ↪ Fin mm),
      Nonempty (((F.reindex e).postcomp h hh) ≅ ((F.postcomp h hh).reindex e)) := by
    intro V W B q r mm mm' F h hh e
    have he : (Iso.refl (((F.reindex e).postcomp h hh).curve.total)).hom ≫
        ((F.postcomp h hh).reindex e).curve.toBase =
        ((F.reindex e).postcomp h hh).curve.toBase :=
      (Category.id_comp _).trans rfl
    have hm : ∀ i, ((F.reindex e).postcomp h hh).curve.marking i ≫
        (Iso.refl (((F.reindex e).postcomp h hh).curve.total)).hom =
        ((F.postcomp h hh).reindex e).curve.marking i := by
      intro i
      show F.curve.marking (e i) ≫ 𝟙 F.curve.total = F.curve.marking (e i)
      simp
    refine ⟨PrestableMap.isoMk (PointedPrestableFamily.isoMk (Iso.refl _) he hm) ?_⟩
    erw [PointedPrestableFamily.isoMk_hom_hom]
    exact Category.id_comp _
  have reindex_trans : ∀ {V B : Scheme.{0}} {q : V ⟶ B} {a b c : ℕ}
      (F : PrestableMap q c) (e1 : Fin b ↪ Fin c) (e2 : Fin a ↪ Fin b),
      Nonempty (((F.reindex e1).reindex e2) ≅ (F.reindex (e2.trans e1))) := by
    intro V B q a b c F e1 e2
    have he : (Iso.refl (((F.reindex e1).reindex e2).curve.total)).hom ≫
        (F.reindex (e2.trans e1)).curve.toBase =
        ((F.reindex e1).reindex e2).curve.toBase :=
      (Category.id_comp _).trans rfl
    have hm : ∀ i, ((F.reindex e1).reindex e2).curve.marking i ≫
        (Iso.refl (((F.reindex e1).reindex e2).curve.total)).hom =
        (F.reindex (e2.trans e1)).curve.marking i := by
      intro i
      show F.curve.marking (e1 (e2 i)) ≫ 𝟙 F.curve.total = F.curve.marking (e1 (e2 i))
      simp
    refine ⟨PrestableMap.isoMk (PointedPrestableFamily.isoMk (Iso.refl _) he hm) ?_⟩
    erw [PointedPrestableFamily.isoMk_hom_hom]
    exact Category.id_comp _
  have pullback_reindex : ∀ {V B T : Scheme.{0}} {q : V ⟶ B} {mm mm' : ℕ}
      (F : PrestableMap q mm) (s : T ⟶ B) (e : Fin mm' ↪ Fin mm),
      Nonempty (((F.pullback s).reindex e) ≅ ((F.reindex e).pullback s)) := by
    intro V B T q mm mm' F s e
    have he : (Iso.refl (((F.pullback s).reindex e).curve.total)).hom ≫
        ((F.reindex e).pullback s).curve.toBase =
        ((F.pullback s).reindex e).curve.toBase :=
      (Category.id_comp _).trans rfl
    have hm : ∀ i, ((F.pullback s).reindex e).curve.marking i ≫
        (Iso.refl (((F.pullback s).reindex e).curve.total)).hom =
        ((F.reindex e).pullback s).curve.marking i := by
      intro i
      exact (Category.comp_id _).trans rfl
    refine ⟨PrestableMap.isoMk (PointedPrestableFamily.isoMk (Iso.refl _) he hm) ?_⟩
    erw [PointedPrestableFamily.isoMk_hom_hom]
    simp only [Iso.refl_hom]
    erw [show (𝟙 (((F.pullback s).reindex e).curve.total) ≫ ((F.reindex e).pullback s).map) =
        ((F.reindex e).pullback s).map from Category.id_comp _]
    refine pullback.hom_ext ?_ ?_
    · have h1 := PrestableMap.pullback_map_fst (F.reindex e) s
      have h2 := PrestableMap.pullback_map_fst F s
      rw [PrestableMap.reindex_map] at h1
      rw [PrestableMap.reindex_map, h1]
      exact h2.symm
    · exact ((F.reindex e).pullback s).w.trans ((F.pullback s).reindex e).w.symm
  have emb_trans : ∀ (n r : ℕ),
      (Fin.castAddEmb (n := n) r).trans Fin.castSuccEmb = Fin.castAddEmb (n := n) (r + 1) := by
    intro n r
    ext i
    rfl
  -- A contraction map base-changed to a geometric point is surjective on source curves.
  have hsurj : ∀ {V B : Scheme.{0}} {q : V ⟶ B} {mm : ℕ} {F : PrestableMap q mm}
      (c : StableMapContraction.StableMapFamilyContraction q mm F)
      (Ω : Type) [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ B),
      Function.Surjective (PrestableMap.pullbackMap s c.c).curve.hom := by
    intro V B q mm F c Ω _ _ s
    obtain ⟨m, X, d, p, e0, e, hp0, hpcomp, heq, hd, -⟩ := c.iteration Ω s
    have hp : ∀ j : Fin (m + 1), Function.Surjective (p j).curve.hom := by
      intro j
      induction j using Fin.induction with
      | zero =>
        rw [hp0]
        simp only [PrestableMap.id_curve, PointedPrestableFamily.id_hom]
        exact Function.surjective_id
      | succ j ih =>
        rw [hpcomp j]
        simp only [PrestableMap.comp_curve, PointedPrestableFamily.comp_hom]
        exact (hd j).1.comp ih
    rw [← heq]
    simp only [PrestableMap.comp_curve, PointedPrestableFamily.comp_hom]
    exact (hsurjPIso e).1.comp ((hp _).comp (hsurjPIso e0).2)
  -- The geometric input: after a finite extension, auxiliary markings make the prestable
  -- model stable, with nonconstant geometric fibres and the same generic fibre.
  have hH1 : ∃ (E : TauCeti.FiniteDVRExtension R K) (r : ℕ)
      (W : PrestableMap (pullback.snd sY
        (Spec.map (CommRingCat.ofHom (algebraMap R E.localRing)) ≫ sR)) (n + r)),
      W.IsStableMap ∧ GenusZero W.curve.toBase ∧
      Nonempty ((((W.pullback (Spec.map (CommRingCat.ofHom
            (algebraMap E.localRing E.extensionField)))).postcomp
          (pullback.map (pullback.snd sY
              (Spec.map (CommRingCat.ofHom (algebraMap R E.localRing)) ≫ sR))
            (Spec.map (CommRingCat.ofHom (algebraMap E.localRing E.extensionField))) sY
            (Spec.map (CommRingCat.ofHom (algebraMap K E.extensionField)) ≫
              (Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ sR))
            (pullback.fst sY (Spec.map (CommRingCat.ofHom (algebraMap R E.localRing)) ≫ sR)) (𝟙 _) (Spec.map (CommRingCat.ofHom (algebraMap R E.localRing)) ≫ sR) (by simp [pullback.condition])
            (by simp only [Category.id_comp, ← Category.assoc, ← Spec.map_comp,
              ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq])) (by simp) : PrestableMap (pullback.snd sY (Spec.map (CommRingCat.ofHom (algebraMap K E.extensionField)) ≫ (Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ sR))) (n + r)).reindex
          (Fin.castAddEmb r) ≅
          ((ξ.obj.of.obj.pullback (Spec.map (CommRingCat.ofHom
              (algebraMap K E.extensionField)))).postcomp
            (pullback.map (pullback.snd sY (Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ sR))
              (Spec.map (CommRingCat.ofHom (algebraMap K E.extensionField))) sY
              (Spec.map (CommRingCat.ofHom (algebraMap K E.extensionField)) ≫
                (Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ sR))
              (pullback.fst sY (Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ sR)) (𝟙 _) (Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ sR) (by simp [pullback.condition]) (by simp)) (by simp) : PrestableMap (pullback.snd sY (Spec.map (CommRingCat.ofHom (algebraMap K E.extensionField)) ≫ (Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ sR))) n))) ∧
      (3 ≤ n ∨ ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω]
        (s : Spec (.of Ω) ⟶ Spec (.of E.localRing)),
        ¬ (Set.range (W.pullback s).map).Subsingleton) := by
    have hprop : IsProper sY := IsGrothendieckProjective.isProper sY
    exact exists_stable_extension_with_markings sY R K sR ζ.of.obj hζp ξ.obj.of.obj hξp ep
  obtain ⟨E, r, W, hWstab, hWgen, hWiso, hWnc⟩ := hH1
  let j : Spec (.of K) ⟶ Spec (.of R) :=
    Spec.map (CommRingCat.ofHom (algebraMap R K))
  let j' : Spec (.of E.extensionField) ⟶ Spec (.of E.localRing) :=
    Spec.map (CommRingCat.ofHom (algebraMap E.localRing E.extensionField))
  let k' : Spec (.of E.extensionField) ⟶ Spec (.of K) :=
    Spec.map (CommRingCat.ofHom (algebraMap K E.extensionField))
  let r' : Spec (.of E.localRing) ⟶ Spec (.of R) :=
    Spec.map (CommRingCat.ofHom (algebraMap R E.localRing))
  let sR' : Spec (.of E.localRing) ⟶ S := r' ≫ sR
  let sK' : Spec (.of E.extensionField) ⟶ S := k' ≫ (j ≫ sR)
  let q' : pullback sY sR' ⟶ Spec (.of E.localRing) := pullback.snd sY sR'
  let canR' : pullback q' j' ⟶ pullback sY sK' :=
    pullback.map q' j' sY sK' (pullback.fst sY sR') (𝟙 _) sR'
      pullback.condition.symm
      (by dsimp [sK', sR', k', j, j', r']
          simp only [Category.id_comp, ← Category.assoc, ← Spec.map_comp,
            ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq])
  let ξKp : PrestableMap (pullback.snd sY sK') n :=
    (ξ.obj.of.obj.pullback k').postcomp
      (pullback.map (pullback.snd sY (Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ sR)) k' sY sK'
        (pullback.fst sY (Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ sR)) (𝟙 _)
        (Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ sR) pullback.condition.symm
        (by show k' ≫ (Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ sR) = 𝟙 _ ≫ (k' ≫ (Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ sR)); simp)) (by simp)
  have hsq : j' ≫ sR' = sK' := by
    show Spec.map (CommRingCat.ofHom (algebraMap E.localRing E.extensionField)) ≫
        (Spec.map (CommRingCat.ofHom (algebraMap R E.localRing)) ≫ sR) =
      Spec.map (CommRingCat.ofHom (algebraMap K E.extensionField)) ≫
        (Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ sR)
    simp only [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      ← IsScalarTower.algebraMap_eq]
  have hcaniso : IsIso canR' := by
    refine ⟨pullback.lift
      (pullback.lift (pullback.fst sY sK') (pullback.snd sY sK' ≫ j')
        (by rw [Category.assoc, hsq]; exact pullback.condition))
      (pullback.snd sY sK') (pullback.lift_snd _ _ _), ?_, ?_⟩
    · refine pullback.hom_ext ?_ ?_
      · refine pullback.hom_ext ?_ ?_
        · show ((pullback.map q' j' sY sK' (pullback.fst sY sR') (𝟙 _) sR'
              pullback.condition.symm _ ≫
            pullback.lift (pullback.lift (pullback.fst sY sK') (pullback.snd sY sK' ≫ j') _)
              (pullback.snd sY sK') _) ≫ pullback.fst q' j') ≫ pullback.fst sY sR' =
            (𝟙 _ ≫ pullback.fst q' j') ≫ pullback.fst sY sR'
          simp only [pullback.map, pullback.lift_fst, pullback.lift_snd, Category.assoc, Category.id_comp, Category.comp_id, hsq] <;> first | exact pullback.condition.symm | rfl
        · show ((pullback.map q' j' sY sK' (pullback.fst sY sR') (𝟙 _) sR'
              pullback.condition.symm _ ≫
            pullback.lift (pullback.lift (pullback.fst sY sK') (pullback.snd sY sK' ≫ j') _)
              (pullback.snd sY sK') _) ≫ pullback.fst q' j') ≫ pullback.snd sY sR' =
            (𝟙 _ ≫ pullback.fst q' j') ≫ pullback.snd sY sR'
          simp only [pullback.map, pullback.lift_fst, pullback.lift_snd, Category.assoc, Category.id_comp, Category.comp_id, hsq]
          rw [← Category.assoc, pullback.lift_snd]
          exact pullback.condition.symm
      · show (pullback.map q' j' sY sK' (pullback.fst sY sR') (𝟙 _) sR'
            pullback.condition.symm _ ≫
          pullback.lift (pullback.lift (pullback.fst sY sK') (pullback.snd sY sK' ≫ j') _)
            (pullback.snd sY sK') _) ≫ pullback.snd q' j' = 𝟙 _ ≫ pullback.snd q' j'
        simp only [pullback.map, pullback.lift_fst, pullback.lift_snd, Category.assoc, Category.id_comp, Category.comp_id, hsq] <;> first | exact pullback.condition.symm | rfl
    · refine pullback.hom_ext ?_ ?_
      · show (pullback.lift (pullback.lift (pullback.fst sY sK') (pullback.snd sY sK' ≫ j') _)
            (pullback.snd sY sK') _ ≫
          pullback.map q' j' sY sK' (pullback.fst sY sR') (𝟙 _) sR' pullback.condition.symm _) ≫
          pullback.fst sY sK' = 𝟙 _ ≫ pullback.fst sY sK'
        simp only [pullback.map, pullback.lift_fst, pullback.lift_snd, Category.assoc, Category.id_comp, Category.comp_id, hsq]
        rw [← Category.assoc, pullback.lift_fst, pullback.lift_fst]
      · show (pullback.lift (pullback.lift (pullback.fst sY sK') (pullback.snd sY sK' ≫ j') _)
            (pullback.snd sY sK') _ ≫
          pullback.map q' j' sY sK' (pullback.fst sY sR') (𝟙 _) sR' pullback.condition.symm _) ≫
          pullback.snd sY sK' = 𝟙 _ ≫ pullback.snd sY sK'
        simp only [pullback.map, pullback.lift_fst, pullback.lift_snd, Category.assoc, Category.id_comp, Category.comp_id, hsq] <;> first | exact pullback.condition.symm | rfl
  have hcanR'w : canR' ≫ pullback.snd sY sK' = pullback.snd q' j' := by
    show pullback.map q' j' sY sK' (pullback.fst sY sR') (𝟙 _) sR' pullback.condition.symm _
      ≫ pullback.snd sY sK' = pullback.snd q' j'
    simp
  -- The identity is a contraction of a stable map.
  have hidcontr : ∀ {V B : Scheme.{0}} {q : V ⟶ B} {mm : ℕ} (F : PrestableMap q mm)
      (hF : F.IsStableMap),
      ∃ c : StableMapContraction.StableMapFamilyContraction q mm F,
        c.target = F := by
    intro V B q mm F hF
    have hproj : IsGrothendieckProjective (𝟙 F.curve.total) := by
      obtain ⟨hqc, hft, hπ⟩ := structure_sheaf_projective_bundle_is_iso F.curve.total
      letI := hqc
      letI := hft
      haveI := hπ
      exact ⟨SheafOfModules.unit F.curve.total.ringCatSheaf, hqc, hft,
        (asIso (Scheme.Modules.projectiveBundleπ
          (SheafOfModules.unit F.curve.total.ringCatSheaf))).inv,
        inferInstance, (asIso _).inv_hom_id⟩
    refine ⟨⟨F, 𝟙 F, ?_, hF, ?_⟩, rfl⟩
    · simp only [PrestableMap.id_curve, PointedPrestableFamily.id_hom]
      exact hproj
    · intro Ω _ _ s
      refine ⟨0, fun _ => F.pullback s, fun j => Fin.elim0 j, fun _ => 𝟙 _, Iso.refl _, Iso.refl _,
        rfl, fun j => Fin.elim0 j, ?_, fun j => Fin.elim0 j, ?_⟩
      · apply PrestableMap.hom_ext
        apply PointedPrestableFamily.hom_ext
        refine pullback.hom_ext ?_ ?_ <;>
          simp [PrestableMap.pullbackMap_curve, PointedPrestableFamily.pullbackMap_hom, pullback.map] <;> rfl
      · exact (PrestableMap.isStableMap_iff F).mp hF Ω s
  -- Forgetting one auxiliary marking of a stable generic fibre stays stable.
  have hmono : ∀ {r : ℕ} (F : PrestableMap (pullback.snd sY sK') (n + (r + 1))),
      Nonempty ((F.reindex (Fin.castAddEmb (r + 1))) ≅ ξKp) → (F.reindex Fin.castSuccEmb).IsStableMap := by
    intro r F hFiso
    obtain ⟨e0⟩ := hFiso
    haveI : IsIso (pullback.map (pullback.snd sY (Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ sR)) k' sY
        (k' ≫ (Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ sR))
        (pullback.fst sY (Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ sR)) (𝟙 _)
        (Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ sR) pullback.condition.symm (by simp)) := by
      have h := Iso.isIso_hom (pullbackLeftPullbackSndIso sY
        (Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ sR) k')
      convert h using 2
      apply pullback.hom_ext <;> simp [pullbackLeftPullbackSndIso, pullback.map]
    have hξKpStab : ξKp.IsStableMap :=
      (PrestableMap.isStableMap_postcomp_iff _ _ _).mpr (hξp.pullback k')
    have hξKpGen : GenusZero ξKp.curve.toBase := by
      show GenusZero ((ξ.obj.of.obj.pullback k').curve.toBase)
      rw [PrestableMap.pullback_curve]
      exact GenusZero.of_isPullback (IsPullback.of_hasPullback _ _) ξ.obj.of.property
    haveI : IsIso e0.hom.curve.hom := by
      refine ⟨e0.inv.curve.hom, ?_, ?_⟩
      · have h2 := congrArg (fun φ : (F.reindex (Fin.castAddEmb (r + 1))) ⟶
            (F.reindex (Fin.castAddEmb (r + 1))) => φ.curve.hom) e0.hom_inv_id
        simp only [PrestableMap.comp_curve, PointedPrestableFamily.comp_hom,
          PrestableMap.id_curve, PointedPrestableFamily.id_hom] at h2
        exact h2
      · have h2 := congrArg (fun φ : ξKp ⟶ ξKp => φ.curve.hom) e0.inv_hom_id
        simp only [PrestableMap.comp_curve, PointedPrestableFamily.comp_hom,
          PrestableMap.id_curve, PointedPrestableFamily.id_hom] at h2
        exact h2
    have hFgen : GenusZero F.curve.toBase := by
      have hsq : IsPullback e0.hom.curve.hom (F.reindex (Fin.castAddEmb (r + 1))).curve.toBase
          ξKp.curve.toBase (𝟙 _) := by
        refine IsPullback.of_iso' (IsPullback.id_horiz ξKp.curve.toBase) (asIso e0.hom.curve.hom)
          (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_ <;>
          simp [e0.hom.curve.hom_comp_toBase]
      exact GenusZero.of_isPullback hsq hξKpGen
    have hFgenG : GenusZero (F.reindex Fin.castSuccEmb).curve.toBase := hFgen
    have hFgen0 : GenusZero (F.reindex (Fin.castAddEmb (r + 1))).curve.toBase := hFgen
    have hF0stab : (F.reindex (Fin.castAddEmb (r + 1))).IsStableMap :=
      PrestableMap.IsStableMap.of_iso e0.symm hξKpStab
    rw [isStableMap_iff_of_genusZero _ hFgenG]
    intro Ω _ _ s E hE
    have hE0 : ((F.reindex (Fin.castAddEmb (r + 1))).pullback s).IsContractedComponent
        (E : Set ((F.reindex (Fin.castAddEmb (r + 1))).pullback s).curve.total) :=
      (PrestableMap.isContractedComponent_iff
        ((F.reindex (Fin.castAddEmb (r + 1))).pullback s)).mpr
        ((PrestableMap.isContractedComponent_iff
          ((F.reindex Fin.castSuccEmb).pullback s)).mp hE)
    have hcount := (isStableMap_iff_of_genusZero _ hFgen0).mp hF0stab Ω s
      (E : Set ((F.reindex (Fin.castAddEmb (r + 1))).pullback s).curve.total) hE0
    dsimp only [] at hcount ⊢
    have hfinB : {y : ((F.reindex Fin.castSuccEmb).pullback s).curve.total |
        y ∉ ((F.reindex Fin.castSuccEmb).pullback s).curve.toBase.smoothLocus ∨
          ∃ i : Fin (n + r), y ∈ Set.range
            (((F.reindex Fin.castSuccEmb).pullback s).curve.marking i)}.Finite := by
      have hfin1 : ((((F.reindex Fin.castSuccEmb).pullback s).curve.toBase.smoothLocus :
          Set ((F.reindex Fin.castSuccEmb).pullback s).curve.total)ᶜ).Finite := by
        have h := AlgebraicGeometry.Scheme.finite_compl_smoothLocus
          ((F.reindex Fin.castSuccEmb).pullback s).curve.total (K := Ω)
          PrestableFamily.atWorstNodalOfRelativeDimensionOne
        simpa [PointedPrestableFamily.over_eq_toBase] using h
      have hfin2 : (⋃ i : Fin (n + r), Set.range
          (((F.reindex Fin.castSuccEmb).pullback s).curve.marking i)).Finite :=
        Set.finite_iUnion fun i => Set.finite_range _
      exact Set.Finite.subset (hfin1.union hfin2) (by
        rintro y (hy | ⟨i, hi⟩)
        · exact Set.mem_union_left _ hy
        · exact Set.mem_union_right _ (Set.mem_iUnion.mpr ⟨i, hi⟩))
    haveI : AlgebraicGeometry.IsFinite
        (((F.reindex Fin.castSuccEmb).pullback s).curve.total.fromSpecResidueField
          hE.mem_irreducibleComponents.1.genericPoint).fromNormalization :=
      HodgeAtoms.isFinite_fromNormalization_fromSpecResidueField Ω
        (((F.reindex Fin.castSuccEmb).pullback s).curve.toBase)
        hE.mem_irreducibleComponents.1.genericPoint
    have hfin : {x : (((F.reindex Fin.castSuccEmb).pullback s).curve.total.fromSpecResidueField
          hE.mem_irreducibleComponents.1.genericPoint).normalization |
        (((F.reindex Fin.castSuccEmb).pullback s).curve.total.fromSpecResidueField
            hE.mem_irreducibleComponents.1.genericPoint).fromNormalization x ∉
          ((F.reindex Fin.castSuccEmb).pullback s).curve.toBase.smoothLocus ∨
          ∃ i : Fin (n + r), (((F.reindex Fin.castSuccEmb).pullback s).curve.total.fromSpecResidueField
              hE.mem_irreducibleComponents.1.genericPoint).fromNormalization x ∈ Set.range
            (((F.reindex Fin.castSuccEmb).pullback s).curve.marking i)}.Finite := by
      exact AlgebraicGeometry.Scheme.Hom.finite_preimage _ hfinB
    refine le_trans hcount (Set.ncard_le_ncard ?_ hfin)
    rintro x (hx | ⟨j, hj⟩)
    · exact Or.inl hx
    · exact Or.inr ⟨Fin.castAddEmb r j, hj⟩
  -- Forget the auxiliary markings one at a time.
  have iter : ∀ (r : ℕ) (Wm : PrestableMap q' (n + r)),
      Wm.IsStableMap → GenusZero Wm.curve.toBase →
      (3 ≤ n ∨ ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω]
        (s : Spec (.of Ω) ⟶ Spec (.of E.localRing)),
        ¬ (Set.range (Wm.pullback s).map).Subsingleton) →
      Nonempty ((((Wm.pullback j').postcomp canR' hcanR'w).reindex
        (Fin.castAddEmb r)) ≅ ξKp) →
      ∃ Wn : PrestableMap q' n, Wn.IsStableMap ∧ GenusZero Wn.curve.toBase ∧
        Nonempty ((((Wn.pullback j').postcomp canR' hcanR'w).reindex
          (Fin.castAddEmb 0)) ≅ ξKp) ∧
        (3 ≤ n ∨ ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω]
          (s : Spec (.of Ω) ⟶ Spec (.of E.localRing)),
          ¬ (Set.range (Wn.pullback s).map).Subsingleton) := by
    intro r
    induction r with
    | zero =>
      intro Wm h1 h2 h3 h4
      exact ⟨Wm, h1, h2, h4, h3⟩
    | succ r ih =>
      intro Wm h1 h2 h3 h4
      have hrange : ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω]
          (s : Spec (.of Ω) ⟶ Spec (.of E.localRing)),
          3 ≤ n + r ∨ ¬ (Set.range (Wm.pullback s).map).Subsingleton := by
        intro Ω _ _ s
        rcases h3 with hn | hNC
        · exact Or.inl (by omega)
        · exact Or.inr (hNC Ω s)
      haveI : IsGrothendieckProjective q' := projBC sR'
      obtain ⟨c, hcgen, hcuniq, hcbc⟩ := forgetOne_stabilization q' (n + r) Wm h1 h2 hrange
      have hP' : 3 ≤ n ∨ ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω]
          (s : Spec (.of Ω) ⟶ Spec (.of E.localRing)),
          ¬ (Set.range (c.target.pullback s).map).Subsingleton := by
        rcases h3 with hn | hNC
        · exact Or.inl hn
        refine Or.inr (fun Ω _ _ s hsub => ?_)
        apply hNC Ω s
        obtain ⟨ι⟩ := pullback_reindex Wm s Fin.castSuccEmb
        have hr1 : Set.range (Wm.pullback s).map =
            Set.range ((Wm.reindex Fin.castSuccEmb).pullback s).map := by
          show Set.range ((Wm.pullback s).reindex Fin.castSuccEmb).map =
            Set.range ((Wm.reindex Fin.castSuccEmb).pullback s).map
          exact range_iso ι
        have hr2 : Set.range ((Wm.reindex Fin.castSuccEmb).pullback s).map =
            Set.range ⇑((PrestableMap.pullbackMap s c.c).curve.hom ≫
              (c.target.pullback s).map) := by
          rw [(PrestableMap.pullbackMap s c.c).hom_comp_map]
        have hrr : Set.range ⇑((PrestableMap.pullbackMap s c.c).curve.hom ≫
            (c.target.pullback s).map) = Set.range (c.target.pullback s).map := by
          ext y
          constructor
          · rintro ⟨x, rfl⟩
            exact ⟨(PrestableMap.pullbackMap s c.c).curve.hom x, rfl⟩
          · rintro ⟨z, rfl⟩
            obtain ⟨x, hx⟩ := hsurj c Ω s z
            refine ⟨x, ?_⟩
            show (c.target.pullback s).map ((PrestableMap.pullbackMap s c.c).curve.hom x) =
              (c.target.pullback s).map z
            rw [hx]
        rw [hr1, hr2, hrr]
        exact hsub
      have hgen' : Nonempty ((((c.target.pullback j').postcomp canR' hcanR'w).reindex
          (Fin.castAddEmb r)) ≅ ξKp) := by
        have hFstab : (((Wm.pullback j').postcomp canR' hcanR'w).reindex
            Fin.castSuccEmb).IsStableMap :=
          hmono _ h4
        have hFstab2 : ((Wm.pullback j').reindex Fin.castSuccEmb).IsStableMap := by
          haveI : IsIso canR' := hcaniso
          obtain ⟨ι⟩ := postcomp_reindex (Wm.pullback j') canR' hcanR'w Fin.castSuccEmb
          exact (PrestableMap.isStableMap_postcomp_iff _ canR' hcanR'w).mp
            (PrestableMap.IsStableMap.of_iso ι.symm hFstab)
        have hgenpull : GenusZero (Wm.pullback j').curve.toBase := by
          rw [PrestableMap.pullback_curve]
          exact GenusZero.of_isPullback (IsPullback.of_hasPullback Wm.curve.toBase j') h2
        haveI : IsGrothendieckProjective (pullback.snd q' j') := projBC j'
        have hrangeK : ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω]
            (s : Spec (.of Ω) ⟶ Spec (.of E.extensionField)),
            3 ≤ n + r ∨ ¬ (Set.range ((Wm.pullback j').pullback s).map).Subsingleton := by
          intro Ω _ _ s
          by_cases h3r : 3 ≤ n + r
          · exact Or.inl h3r
          · refine Or.inr ?_
            intro hsub
            have hNC : ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω]
                (s : Spec (.of Ω) ⟶ Spec (.of E.localRing)),
                ¬ (Set.range (Wm.pullback s).map).Subsingleton := by
              rcases h3 with hn | hNC
              · exact absurd hn (by omega)
              · exact hNC
            apply hNC Ω (s ≫ j')
            intro x hx y hy
            obtain ⟨a, rfl⟩ := hx
            obtain ⟨b, rfl⟩ := hy
            have hinj : Function.Injective (pullbackLeftPullbackSndIso q' j' s).inv := by
              apply Function.LeftInverse.injective
                (g := (pullbackLeftPullbackSndIso q' j' s).hom)
              intro z
              simpa using congrFun (congrArg
                (fun f : pullback q' (s ≫ j') ⟶ pullback q' (s ≫ j') => (⇑f))
                (pullbackLeftPullbackSndIso q' j' s).inv_hom_id) z
            have e1 : ∀ z : (Wm.pullback (s ≫ j')).curve.total,
                (pullbackLeftPullbackSndIso q' j' s).inv ((Wm.pullback (s ≫ j')).map z) =
                  ((Wm.pullback j').pullback s).map
                    ((Wm.pullbackCompIso j' s).inv.curve.hom z) := by
              intro z
              have hc := congrFun (congrArg
                (fun f : ((Wm.pullback j').pullback s).curve.total ⟶
                  pullback q' (s ≫ j') => (⇑f))
                (Wm.pullbackCompIso j' s).hom.hom_comp_map)
                ((Wm.pullbackCompIso j' s).inv.curve.hom z)
              simp only [PrestableMap.postcomp_map] at hc
              have hc' : (Wm.pullback (s ≫ j')).map
                  ((Wm.pullbackCompIso j' s).hom.curve.hom
                    ((Wm.pullbackCompIso j' s).inv.curve.hom z)) =
                  (pullbackLeftPullbackSndIso q' j' s).hom
                    (((Wm.pullback j').pullback s).map
                      ((Wm.pullbackCompIso j' s).inv.curve.hom z)) := hc
              have hid : (Wm.pullbackCompIso j' s).hom.curve.hom
                  ((Wm.pullbackCompIso j' s).inv.curve.hom z) = z := by
                have h2 := congrFun (congrArg
                  (fun f : (Wm.pullback (s ≫ j')).curve.total ⟶
                    (Wm.pullback (s ≫ j')).curve.total => (⇑f))
                  (congrArg (fun f : (Wm.pullback (s ≫ j')) ⟶ (Wm.pullback (s ≫ j')) =>
                    f.curve.hom)
                    (Wm.pullbackCompIso j' s).inv_hom_id)) z
                simp only [PrestableMap.comp_curve, PointedPrestableFamily.comp_hom,
                  PrestableMap.id_curve, PointedPrestableFamily.id_hom] at h2
                exact h2
              rw [hid] at hc'
              calc (pullbackLeftPullbackSndIso q' j' s).inv ((Wm.pullback (s ≫ j')).map z)
                  = (pullbackLeftPullbackSndIso q' j' s).inv
                      ((pullbackLeftPullbackSndIso q' j' s).hom
                        (((Wm.pullback j').pullback s).map
                          ((Wm.pullbackCompIso j' s).inv.curve.hom z))) := by rw [hc']
                _ = ((Wm.pullback j').pullback s).map
                      ((Wm.pullbackCompIso j' s).inv.curve.hom z) := by
                      simpa using congrFun (congrArg
                        (fun f : pullback (pullback.snd q' j') s ⟶
                          pullback (pullback.snd q' j') s => (⇑f))
                        (pullbackLeftPullbackSndIso q' j' s).inv_hom_id)
                        (((Wm.pullback j').pullback s).map
                          ((Wm.pullbackCompIso j' s).inv.curve.hom z))
            apply hinj
            rw [e1 a, e1 b]
            exact hsub ⟨_, rfl⟩ ⟨_, rfl⟩
        obtain ⟨cf, hcfgen, hcfuniq, -⟩ := forgetOne_stabilization (pullback.snd q' j') (n + r)
          (Wm.pullback j') (h1.pullback j') hgenpull hrangeK
        obtain ⟨c', e', he'⟩ := hcbc j'
        obtain ⟨idc, hidc⟩ := hidcontr ((Wm.pullback j').reindex Fin.castSuccEmb) hFstab2
        obtain ⟨e1, -, -⟩ := hcfuniq c'
        obtain ⟨e2, -, -⟩ := hcfuniq idc
        rw [hidc] at e2
        refine ⟨((PrestableMap.reindexFunctor (Fin.castAddEmb r)).mapIso
          ((PrestableMap.postcompFunctor canR' hcanR'w).mapIso e'.symm)).trans
          (((PrestableMap.reindexFunctor (Fin.castAddEmb r)).mapIso
            ((PrestableMap.postcompFunctor canR' hcanR'w).mapIso
              (e2.symm.trans e1).symm)).trans
          (((PrestableMap.reindexFunctor (Fin.castAddEmb r)).mapIso
            (postcomp_reindex (Wm.pullback j') canR' hcanR'w Fin.castSuccEmb).some).trans
          (((reindex_trans ((Wm.pullback j').postcomp canR' hcanR'w) Fin.castSuccEmb
              (Fin.castAddEmb r)).some).trans
            ((eqToIso (congrArg
              (fun e => ((Wm.pullback j').postcomp canR' hcanR'w).reindex e)
              (emb_trans n r))).trans h4.some))))⟩
      exact ih c.target c.stable hcgen hP' hgen'
  obtain ⟨Wn, hWn, hWngen, hWniso, -⟩ := iter r W hWstab hWgen hWnc hWiso
  let hWnObj : MarkedMapObject sY sR' n :=
    Core.mk (ObjectProperty.FullSubcategory.mk Wn hWngen)
  let hξ' : (stableMapSlicePseudofunctor sY n).obj (.mk (op (Over.mk sR'))) :=
    ⟨hWnObj, stableMapObjectProperty_prop_iff.mpr hWn⟩
  refine ⟨E, hξ', ⟨?_⟩⟩
  have hpre : (((markedMapSlicePseudofunctor sY n).map
        (Over.homMk j' hsq : Over.mk sK' ⟶ Over.mk sR').op.toLoc).toFunctor.obj
        hWnObj).of.obj ≅
      (((markedMapSlicePseudofunctor sY n).map
        (Over.homMk k' (show k' ≫ (j ≫ sR) = sK' from rfl) :
          Over.mk sK' ⟶ Over.mk (j ≫ sR)).op.toLoc).toFunctor.obj ξ.obj).of.obj :=
    (reindex_zero ((Wn.pullback j').postcomp canR' hcanR'w)).some.symm.trans hWniso.some
  haveI := stableMapObjectProperty_isClosed sY n
  have h1 : (((stableMapObjectProperty sY n).map
        (Over.homMk (Spec.map (CommRingCat.ofHom (algebraMap E.localRing E.extensionField)))
          (by dsimp [sK', sR', k', j, j', r']
              simp only [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
                ← IsScalarTower.algebraMap_eq]) :
          Over.mk sK' ⟶ Over.mk sR').op.toLoc).obj hξ').obj =
      ((markedMapSlicePseudofunctor sY n).map
        (Over.homMk j' hsq : Over.mk sK' ⟶ Over.mk sR').op.toLoc).toFunctor.obj hWnObj :=
    rfl
  have h2 : (((stableMapObjectProperty sY n).map
        (Over.homMk (Spec.map (CommRingCat.ofHom (algebraMap K E.extensionField))) rfl :
          Over.mk sK' ⟶ Over.mk (j ≫ sR)).op.toLoc).obj ξ).obj =
      ((markedMapSlicePseudofunctor sY n).map
        (Over.homMk k' (show k' ≫ (j ≫ sR) = sK' from rfl) :
          Over.mk sK' ⟶ Over.mk (j ≫ sR)).op.toLoc).toFunctor.obj ξ.obj :=
    rfl
  exact ObjectProperty.isoMk _
    ((eqToIso h1).trans
      ((Core.isoMk (ObjectProperty.isoMk _ hpre)).trans (eqToIso h2.symm)))

end HodgeAtoms.Stack
