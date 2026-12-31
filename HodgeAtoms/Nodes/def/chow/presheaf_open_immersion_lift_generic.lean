module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.points_topology
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.CategoryTheory.MorphismProperty.Representable
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- A scheme map into a presheaf with its points topology lifts through a representable open
immersion from an integral scheme when all its point images are generic in the whole point space.
The lift sends every point to the integral scheme's generic point. -/
@[blueprint "presheaf_open_immersion_lift_generic"]
theorem presheafOpenImmersion_lift_generic {M : SchemePresheaf.{u}} {V T : Scheme.{u}}
    [IsIntegral V] (j : yoneda.obj V ⟶ M) (hj : (@IsOpenImmersion).presheaf j)
    (a : yoneda.obj T ⟶ M)
    (ha : ∀ t : T, IsGenericPoint (Points.map a (schemePoint T t)) Set.univ) :
    ∃ f : T ⟶ V, yoneda.map f ≫ j = a ∧ ∀ t : T, f t = genericPoint V := by
  let W := hj.rep.pullback a
  let p := hj.rep.snd a
  have hmono : Mono j := MorphismProperty.presheaf_mono_of_le
    IsOpenImmersion.le_monomorphisms hj
  have happ_inj (L : Scheme.{u}) : Function.Injective (j.app (op L)) := by
    rw [← mono_iff_injective]
    infer_instance
  have hmap_inj : Function.Injective (fun y : V =>
      Points.map j (schemePoint V y)) := by
    intro y z hyz
    let xy : Spec (V.residueField y) ⟶ V := V.fromSpecResidueField y
    let xz : Spec (V.residueField z) ⟶ V := V.fromSpecResidueField z
    obtain ⟨L, hL, i, k, he⟩ := (points_mk_eq_iff (X := M)
      (a := ⟨Spec (V.residueField y), ⟨V.residueField y, Field.toIsField _, ⟨Iso.refl _⟩⟩,
        j.app _ xy⟩)
      (b := ⟨Spec (V.residueField z), ⟨V.residueField z, Field.toIsField _, ⟨Iso.refl _⟩⟩,
        j.app _ xz⟩)).1 (by simpa only [schemePoint, Points.map_mk, xy, xz] using hyz)
    have hEq : j.app (op L) (i ≫ xy) = j.app (op L) (k ≫ xz) := by
      calc j.app (op L) (i ≫ xy)
          = j.app (op L) ((yoneda.obj V).map i.op xy) := by simp
        _ = M.map i.op (j.app _ xy) := by simpa using j.naturality_apply i.op xy
        _ = M.map k.op (j.app _ xz) := he
        _ = j.app (op L) ((yoneda.obj V).map k.op xz) := by
            simpa using (j.naturality_apply k.op xz).symm
        _ = j.app (op L) (k ≫ xz) := by simp
    have hmaps : i ≫ xy = k ≫ xz := happ_inj L hEq
    have hL_nonempty : Nonempty L := by
      obtain ⟨K, hK, ⟨e⟩⟩ := hL
      let _ := hK.toField
      let e : L ≅ Spec (CommRingCat.of K) := e
      exact ⟨e.inv default⟩
    let pt : L := Classical.choice hL_nonempty
    have hv : (i ≫ xy) pt = (k ≫ xz) pt := congrArg (fun g : L ⟶ V => g pt) hmaps
    rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply,
      Scheme.fromSpecResidueField_apply y (i pt),
      Scheme.fromSpecResidueField_apply z (k pt)] at hv
    exact hv
  have hfield_nonempty {S : Scheme.{u}} (hS : IsSpecOfField S) : Nonempty S := by
    obtain ⟨K, hK, ⟨e⟩⟩ := hS
    let _ := hK.toField
    let e : S ≅ Spec (CommRingCat.of K) := e
    exact ⟨e.inv default⟩
  have hschemePoint_map {X Y : Scheme.{u}} (v : X ⟶ Y) (z : X) :
      Points.map (yoneda.map v) (schemePoint X z) = schemePoint Y (v z) := by
    simp only [schemePoint, Points.map_mk]
    refine Points.sound ⟨Spec (X.residueField z),
      ⟨X.residueField z, Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 _,
      Spec.map (v.residueFieldMap z), ?_⟩
    simp only [yoneda_obj_map, yoneda_map_app, op_id, unop_id, Quiver.Hom.unop_op,
      Category.id_comp]
    exact (Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField v z).symm
  have hchart {X : Scheme.{u}} (g : yoneda.obj X ⟶ M)
      (hg : (@IsOpenImmersion).presheaf g) (U : Scheme.{u})
      (u : yoneda.obj U ⟶ M) :
      (fun z : U => Points.map u (schemePoint U z)) ⁻¹' Set.range (Points.map g) =
        Set.range (hg.rep.snd u) := by
    ext z
    constructor
    · intro hz
      obtain ⟨q, hq⟩ := hz
      revert hq
      refine Points.ind ?_ q
      intro b hq
      let xy : Spec (U.residueField z) ⟶ U := U.fromSpecResidueField z
      obtain ⟨L, hL, i, k, he⟩ := (points_mk_eq_iff (X := M)
        (a := ⟨b.S, b.isSpecOfField, g.app _ b.x⟩)
        (b := ⟨Spec (U.residueField z), ⟨U.residueField z, Field.toIsField _, ⟨Iso.refl _⟩⟩,
          u.app _ xy⟩)).1 (by simpa only [schemePoint, Points.map_mk, xy] using hq)
      have hEq : g.app (op L) (i ≫ b.x) = u.app (op L) (k ≫ xy) := by
        calc g.app (op L) (i ≫ b.x)
            = g.app (op L) ((yoneda.obj X).map i.op b.x) := by simp
          _ = M.map i.op (g.app _ b.x) := by simpa using (g.naturality_apply i.op b.x)
          _ = M.map k.op (u.app _ xy) := he
          _ = u.app (op L) ((yoneda.obj U).map k.op xy) := by
              simpa using (u.naturality_apply k.op xy).symm
          _ = u.app (op L) (k ≫ xy) := by simp
      have hnat : yoneda.map (i ≫ b.x) ≫ g = yoneda.map (k ≫ xy) ≫ u := by
        apply yonedaEquiv.injective
        rw [yonedaEquiv_comp, yonedaEquiv_comp, yonedaEquiv_yoneda_map,
          yonedaEquiv_yoneda_map]
        exact hEq
      let ℓ : L ⟶ hg.rep.pullback u := hg.rep.lift' (i ≫ b.x) (k ≫ xy) hnat
      let pt : L := Classical.choice (hfield_nonempty hL)
      refine ⟨ℓ pt, ?_⟩
      rw [← Scheme.Hom.comp_apply ℓ (hg.rep.snd u), hg.rep.lift'_snd (i ≫ b.x)
        (k ≫ xy) hnat, Scheme.Hom.comp_apply]
      exact Scheme.fromSpecResidueField_apply z (k pt)
    · rintro ⟨x, rfl⟩
      refine ⟨Points.map (yoneda.map (hg.rep.fst' u))
        (schemePoint (hg.rep.pullback u) x), ?_⟩
      have hw : yoneda.map (hg.rep.fst' u) ≫ g = yoneda.map (hg.rep.snd u) ≫ u := by
        simpa [hg.rep.map_fst' u] using hg.rep.w u
      calc Points.map g (Points.map (yoneda.map (hg.rep.fst' u))
              (schemePoint (hg.rep.pullback u) x))
          = Points.map g (schemePoint X (hg.rep.fst' u x)) := by rw [hschemePoint_map]
        _ = Points.map u (Points.map (yoneda.map (hg.rep.snd u))
              (schemePoint (hg.rep.pullback u) x)) := by
            rw [← hschemePoint_map, ← pointsMap_comp, hw, pointsMap_comp]
        _ = Points.map u (schemePoint U (hg.rep.snd u x)) := by rw [hschemePoint_map]
  have hOpenRange {X : Scheme.{u}} (g : yoneda.obj X ⟶ M)
      (hg : (@IsOpenImmersion).presheaf g) : IsOpen (Set.range (Points.map g)) := by
    rw [isOpen_iSup_iff]
    intro U
    rw [isOpen_iSup_iff]
    intro u
    rw [isOpen_coinduced, hchart g hg U u]
    exact (hg.property_snd u).isOpen_range
  have hrestriction {O : V.Opens} :
      (@IsOpenImmersion).presheaf (yoneda.map O.ι ≫ j) :=
    MorphismProperty.comp_mem _ _ _
      (MorphismProperty.relative_map_iff.mpr (inferInstance : IsOpenImmersion O.ι)) hj
  have hp : IsOpenImmersion p := hj.property_snd a
  have hsurj : Function.Surjective p := by
    intro t
    have hne : (Set.univ ∩ Set.range (Points.map j)).Nonempty :=
      ⟨Points.map j (schemePoint V (genericPoint V)), Set.mem_univ _, Set.mem_range_self _⟩
    have hxt : Points.map a (schemePoint T t) ∈ Set.range (Points.map j) :=
      (ha t).mem_open_set_iff (hOpenRange j hj) |>.2 hne
    have ht : t ∈ (fun y : T => Points.map a (schemePoint T y)) ⁻¹'
        Set.range (Points.map j) := hxt
    rw [hchart j hj T a] at ht
    exact Set.mem_range.mp ht
  have hpIso : IsIso p :=
    (isIso_iff_isOpenImmersion_and_surjective p).2 ⟨hp, (surjective_iff p).2 hsurj⟩
  haveI : IsIso p := hpIso
  let f : T ⟶ V := inv p ≫ hj.rep.fst' a
  have hfac : yoneda.map f ≫ j = a := by
    calc yoneda.map f ≫ j
        = yoneda.map (inv p) ≫ (yoneda.map (hj.rep.fst' a) ≫ j) := by
            simp [f, Functor.map_comp, Category.assoc]
      _ = yoneda.map (inv p) ≫ (hj.rep.fst a ≫ j) := by rw [hj.rep.map_fst' a]
      _ = yoneda.map (inv p) ≫ (yoneda.map p ≫ a) := by rw [hj.rep.w a]
      _ = (yoneda.map (inv p) ≫ yoneda.map p) ≫ a := by simp
      _ = a := by simp
  have hgen : ∀ t : T, f t = genericPoint V := by
    intro t
    have hgeneric : IsGenericPoint (f t) Set.univ := by
      apply (isGenericPoint_iff_specializes).2
      intro z
      constructor
      · intro _
        exact Set.mem_univ z
      · intro _
        rw [specializes_iff_forall_open]
        intro O hO hzO
        let U : V.Opens := ⟨O, hO⟩
        let UScheme : Scheme.{u} := U
        let gO : yoneda.obj UScheme ⟶ M := yoneda.map (U.ι) ≫ j
        have hgO : (@IsOpenImmersion).presheaf gO := hrestriction
        have hO_nonempty : O.Nonempty := ⟨z, hzO⟩
        have hU_nonempty : Nonempty U := by
          obtain ⟨y, hy⟩ := hO_nonempty
          exact ⟨⟨y, hy⟩⟩
        have hne : (Set.univ ∩ Set.range (Points.map gO)).Nonempty := by
          refine ⟨Points.map gO (schemePoint UScheme (Classical.choice hU_nonempty)), ?_, ?_⟩
          · exact Set.mem_univ _
          · exact Set.mem_range_self _
        have hxt : Points.map a (schemePoint T t) ∈ Set.range (Points.map gO) :=
          (ha t).mem_open_set_iff (hOpenRange gO hgO) |>.2 hne
        have ht : t ∈ (fun y : T => Points.map a (schemePoint T y)) ⁻¹'
            Set.range (Points.map gO) := hxt
        rw [hchart gO hgO T a] at ht
        obtain ⟨w, hw⟩ := Set.mem_range.mp ht
        let y : U := hgO.rep.fst' a w
        have hpull : yoneda.map (hgO.rep.fst' a) ≫ gO =
            yoneda.map (hgO.rep.snd a) ≫ a := by
          simpa [hgO.rep.map_fst' a] using hgO.rep.w a
        have hgy : Points.map gO (schemePoint UScheme y) = Points.map a (schemePoint T t) := by
          calc Points.map gO (schemePoint UScheme y)
              = Points.map gO (Points.map (yoneda.map (hgO.rep.fst' a))
                  (schemePoint (hgO.rep.pullback a) w)) := by rw [← hschemePoint_map]
            _ = Points.map a (Points.map (yoneda.map (hgO.rep.snd a))
                  (schemePoint (hgO.rep.pullback a) w)) := by
                rw [← pointsMap_comp, hpull, pointsMap_comp]
            _ = Points.map a (schemePoint T t) := by rw [hschemePoint_map, hw]
        have hja : Points.map j (schemePoint V (f t)) =
            Points.map a (schemePoint T t) := by
          calc Points.map j (schemePoint V (f t))
              = Points.map j (Points.map (yoneda.map f) (schemePoint T t)) := by
                  rw [← hschemePoint_map]
            _ = Points.map a (schemePoint T t) := by rw [← pointsMap_comp, hfac]
        have hg_to_j : Points.map gO (schemePoint UScheme y) =
            Points.map j (schemePoint V (U.ι y)) := by
          change Points.map (yoneda.map U.ι ≫ j) (schemePoint U y) = _
          rw [pointsMap_comp, hschemePoint_map]
        have hmap : Points.map j (schemePoint V (f t)) =
            Points.map j (schemePoint V (U.ι y)) := hja.trans (hgy.symm.trans hg_to_j)
        have hpoint : f t = U.ι y := hmap_inj hmap
        rw [hpoint, Scheme.Opens.ι_apply]
        exact y.property
    exact IsGenericPoint.eq hgeneric (genericPoint_spec V)
  exact ⟨f, hfac, hgen⟩

end HodgeAtoms.Stack
