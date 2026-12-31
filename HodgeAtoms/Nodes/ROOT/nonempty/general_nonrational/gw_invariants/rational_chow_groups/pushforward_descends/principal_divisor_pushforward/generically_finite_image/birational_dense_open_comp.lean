module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.points_topology
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry_public.representedCommonOpen_geometry

@[expose] public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Represented dense open witnesses to birationality compose by intersecting them in the
intermediate presheaf. -/
@[blueprint "birational_dense_open_comp"]
theorem birationalDenseOpen_comp {X Y Z : SchemePresheaf.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (hf : ∃ (U : Scheme.{u}) (i : yoneda.obj U ⟶ X) (j : yoneda.obj U ⟶ Y),
      Nonempty U ∧ (@IsOpenImmersion).presheaf i ∧ DenseRange (Points.map i) ∧
      (@IsOpenImmersion).presheaf j ∧ DenseRange (Points.map j) ∧ i ≫ f = j)
    (hg : ∃ (V : Scheme.{u}) (j : yoneda.obj V ⟶ Y) (k : yoneda.obj V ⟶ Z),
      Nonempty V ∧ (@IsOpenImmersion).presheaf j ∧ DenseRange (Points.map j) ∧
      (@IsOpenImmersion).presheaf k ∧ DenseRange (Points.map k) ∧ j ≫ g = k) :
    ∃ (W : Scheme.{u}) (i : yoneda.obj W ⟶ X) (k : yoneda.obj W ⟶ Z),
      Nonempty W ∧ (@IsOpenImmersion).presheaf i ∧ DenseRange (Points.map i) ∧
      (@IsOpenImmersion).presheaf k ∧ DenseRange (Points.map k) ∧ i ≫ (f ≫ g) = k := by
  classical
  obtain ⟨U, iU, jU, hU, hiU, hdiU, hjU, hdjU, hij⟩ := hf
  obtain ⟨V, jV, kV, hV, hjV, hdjV, hkV, hdkV, hjk⟩ := hg
  -- Every point of `|h_T|` is a scheme-point, and scheme morphisms act on them.
  have schemePoint_surj : ∀ (T : Scheme.{u}) (p : Points (yoneda.obj T)),
      ∃ x : T, schemePoint T x = p := by
    intro T p
    refine Points.ind (fun fp => ?_) p
    obtain ⟨K, hK, ⟨e⟩⟩ := fp.isSpecOfField
    let _ := hK.toField
    let e : fp.S ≅ Spec (CommRingCat.of K) := e
    let s0 : fp.S := e.inv default
    let φ : fp.S ⟶ T := fp.x
    refine ⟨φ s0, Points.sound ⟨Spec (fp.S.residueField s0),
      ⟨fp.S.residueField s0, Field.toIsField _, ⟨Iso.refl _⟩⟩,
      Spec.map (φ.residueFieldMap s0), fp.S.fromSpecResidueField s0, ?_⟩⟩
    exact Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField φ s0
  have schemePoint_map : ∀ {A B : Scheme.{u}} (v : A ⟶ B) (z : A),
      Points.map (yoneda.map v) (schemePoint A z) = schemePoint B (v z) := by
    intro A B v z
    simp only [schemePoint, Points.map_mk]
    refine Points.sound ⟨Spec (A.residueField z),
      ⟨A.residueField z, Field.toIsField _, ⟨Iso.refl _⟩⟩,
      𝟙 _, Spec.map (v.residueFieldMap z), ?_⟩
    simp only [yoneda_obj_map, yoneda_map_app, op_id, unop_id, Quiver.Hom.unop_op,
      Category.id_comp]
    exact (Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField v z).symm
  have schemePoint_surjective (T : Scheme.{u}) : Function.Surjective (schemePoint T) :=
    fun p => schemePoint_surj T p
  have schemePoint_continuous (T : Scheme.{u}) : Continuous (schemePoint T) := by
    have hfun : schemePoint T = fun y : T =>
        Points.map (𝟙 (yoneda.obj T)) (schemePoint T y) := by
      funext y
      exact (pointsMap_id _ _).symm
    rw [hfun]
    exact continuous_iSup_rng (i := T)
      (continuous_iSup_rng (i := 𝟙 (yoneda.obj T)) continuous_coinduced_rng)
  -- Zariski density of a scheme map is density of the induced map on representable points.
  have points_dense_of_scheme {A B : Scheme.{u}} (φ : A ⟶ B) (hφ : DenseRange φ) :
      DenseRange (Points.map (yoneda.map φ)) := by
    have hfun : Points.map (yoneda.map φ) ∘ schemePoint A = schemePoint B ∘ φ := by
      funext z
      exact schemePoint_map φ z
    have hrange : Set.range (Points.map (yoneda.map φ)) = Set.range (schemePoint B ∘ φ) := by
      rw [← hfun, Set.range_comp, (schemePoint_surjective A).range_eq, Set.image_univ]
    have hdense_comp : DenseRange (schemePoint B ∘ φ) :=
      (by
        rw [DenseRange, (schemePoint_surjective B).range_eq]
        exact dense_univ : DenseRange (schemePoint B)).comp
        hφ (schemePoint_continuous B)
    rw [DenseRange, hrange]
    exact hdense_comp
  -- Intersect the two dense represented opens of `Y`.
  let e : Y ≅ Y := Iso.refl Y
  have hgeo := representedCommonOpen_geometry Y Y e U V jU jV hjU hjV hdjU hdjV
  let W : Scheme.{u} := hjV.rep.pullback (jU ≫ e.hom)
  let pU : W ⟶ U := hjV.rep.snd (jU ≫ e.hom)
  let pV : W ⟶ V := hjV.rep.fst' (jU ≫ e.hom)
  have hpU_open : IsOpenImmersion pU := hjV.property_snd (jU ≫ e.hom)
  have hpV_open : IsOpenImmersion pV := hgeo.1
  have hdenseU : DenseRange pU := hgeo.2.1
  have hdenseV : DenseRange pV := hgeo.2.2
  have hWne : Nonempty W := hdenseU.nonempty (h := hU)
  let iW : yoneda.obj W ⟶ X := yoneda.map pU ≫ iU
  let kW : yoneda.obj W ⟶ Z := yoneda.map pV ≫ kV
  have hiW : (@IsOpenImmersion).presheaf iW := by
    have hip : (@IsOpenImmersion).presheaf (yoneda.map pU) :=
      MorphismProperty.relative_map_iff.mpr hpU_open
    exact MorphismProperty.comp_mem _ _ _ hip hiU
  have hkW : (@IsOpenImmersion).presheaf kW := by
    have hkp : (@IsOpenImmersion).presheaf (yoneda.map pV) :=
      MorphismProperty.relative_map_iff.mpr hpV_open
    exact MorphismProperty.comp_mem _ _ _ hkp hkV
  have hsq : yoneda.map pV ≫ jV = yoneda.map pU ≫ (jU ≫ e.hom) := by
    simpa [pU, pV, hjV.rep.map_fst' (jU ≫ e.hom)] using hjV.rep.w (jU ≫ e.hom)
  have hsq' : yoneda.map pV ≫ jV = yoneda.map pU ≫ jU := by
    simpa [e, Iso.refl_hom, Category.comp_id] using hsq
  have hcomm : iW ≫ (f ≫ g) = kW := by
    dsimp only [iW, kW]
    trans yoneda.map pU ≫ jU ≫ g
    · rw [Category.assoc]
      conv_lhs =>
        rw [← Category.assoc iU f g]
        rw [hij]
    · rw [← Category.assoc (yoneda.map pU) jU g, ← hsq', Category.assoc, hjk]
  have hdiW : DenseRange (Points.map iW) := by
    dsimp only [iW]
    have hpts : DenseRange (Points.map (yoneda.map pU)) := points_dense_of_scheme pU hdenseU
    have hfun : Points.map (yoneda.map pU ≫ iU) =
        Points.map iU ∘ Points.map (yoneda.map pU) := by
      funext x
      exact pointsMap_comp (yoneda.map pU) iU x
    rw [DenseRange, hfun]
    exact hdiU.comp hpts (pointsMap_continuous iU)
  have hdkW : DenseRange (Points.map kW) := by
    dsimp only [kW]
    have hpts : DenseRange (Points.map (yoneda.map pV)) := points_dense_of_scheme pV hdenseV
    have hfun : Points.map (yoneda.map pV ≫ kV) =
        Points.map kV ∘ Points.map (yoneda.map pV) := by
      funext x
      exact pointsMap_comp (yoneda.map pV) kV x
    rw [DenseRange, hfun]
    exact hdkV.comp hpts (pointsMap_continuous kV)
  exact ⟨W, iW, kW, hWne, hiW, hdiW, hkW, hdkW, hcomm⟩

end HodgeAtoms.Stack
