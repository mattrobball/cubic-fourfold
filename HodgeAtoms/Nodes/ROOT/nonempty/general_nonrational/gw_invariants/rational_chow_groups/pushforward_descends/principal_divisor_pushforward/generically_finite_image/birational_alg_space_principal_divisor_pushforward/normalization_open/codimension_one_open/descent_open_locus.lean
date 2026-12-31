module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Field.Defs
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.Topology.Constructible
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.instSubsingletonHom_CategoryObjLocallyDiscreteOppositeCatPre
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api.schemePoint_map
import HodgeAtoms.Nodes.«def».stack_layer.points.map
import HodgeAtoms.Nodes.«def».stack_layer.points_topology
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.AlgebraicGeometry.Noetherian

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

private theorem isSpecOfField_subsingleton_nonempty {S : Scheme.{u}} (hS : IsSpecOfField S) :
    Subsingleton S ∧ Nonempty S := by
  rcases hS with ⟨R, hR, ⟨eS⟩⟩
  let _ : Field R := hR.toField
  let eS' : S ≅ Spec (CommRingCat.of R) := eS
  refine ⟨⟨fun a b => ?_⟩, ⟨eS'.inv default⟩⟩
  rw [← Scheme.hom_inv_apply eS' a, ← Scheme.hom_inv_apply eS' b,
    Subsingleton.elim (eS'.hom a) (eS'.hom b)]

private theorem stackPoints_eq_iff {Z : StackInGroupoids.{u}}
    (a b : StackFieldPoint Z.toSchPseudofunctor) :
    (Quot.mk _ a : StackPoints Z) = Quot.mk _ b ↔
      ∃ (L : Scheme.{u}) (_ : IsSpecOfField L) (i₁ : L ⟶ a.S) (j₁ : L ⟶ b.S),
        Nonempty ((Z.toSchPseudofunctor.map i₁.op.toLoc).toFunctor.obj a.x ≅
          (Z.toSchPseudofunctor.map j₁.op.toLoc).toFunctor.obj b.x) := by
  have hEq : Equivalence (fun a b : StackFieldPoint Z.toSchPseudofunctor =>
      ∃ (L : Scheme.{u}) (_ : IsSpecOfField L) (i₁ : L ⟶ a.S) (j₁ : L ⟶ b.S),
        Nonempty ((Z.toSchPseudofunctor.map i₁.op.toLoc).toFunctor.obj a.x ≅
          (Z.toSchPseudofunctor.map j₁.op.toLoc).toFunctor.obj b.x)) :=
    { refl := fun a => ⟨a.S, a.isSpecOfField, 𝟙 a.S, 𝟙 a.S, ⟨Iso.refl _⟩⟩
      symm := fun {a b} ⟨L, hL, i₁, j₁, ⟨α⟩⟩ => ⟨L, hL, j₁, i₁, ⟨α.symm⟩⟩
      trans := fun {a b c} ⟨L1, hL1, i1, j1, ⟨α1⟩⟩ ⟨L2, hL2, i2, j2, ⟨α2⟩⟩ => by
        let pt1 : L1 := Classical.choice (isSpecOfField_subsingleton_nonempty hL1).2
        let pt2 : L2 := Classical.choice (isSpecOfField_subsingleton_nonempty hL2).2
        have hpt : j1 pt1 = i2 pt2 :=
          @Subsingleton.elim _ (isSpecOfField_subsingleton_nonempty b.isSpecOfField).1 _ _
        obtain ⟨z, -, -⟩ :=
          Scheme.Pullback.exists_preimage_pullback (f := j1) (g := i2) pt1 pt2 hpt
        let P := Limits.pullback j1 i2
        let p1 : Spec (P.residueField z) ⟶ L1 :=
          P.fromSpecResidueField z ≫ Limits.pullback.fst j1 i2
        let p2 : Spec (P.residueField z) ⟶ L2 :=
          P.fromSpecResidueField z ≫ Limits.pullback.snd j1 i2
        have hcomp : p1 ≫ j1 = p2 ≫ i2 := by
          simp [p1, p2, Category.assoc, Limits.pullback.condition]
        refine ⟨Spec (P.residueField z),
          ⟨P.residueField z, Field.toIsField _, ⟨Iso.refl _⟩⟩, p1 ≫ i1, p2 ≫ j2, ⟨?_⟩⟩
        let F := Z.toSchPseudofunctor
        have iso1 : (F.map (p1 ≫ i1).op.toLoc).toFunctor.obj a.x ≅
            (F.map p1.op.toLoc).toFunctor.obj ((F.map i1.op.toLoc).toFunctor.obj a.x) :=
          (Cat.Hom.toNatIso (F.mapComp i1.op.toLoc p1.op.toLoc)).app a.x
        have iso2 : (F.map p1.op.toLoc).toFunctor.obj ((F.map j1.op.toLoc).toFunctor.obj b.x) ≅
            (F.map (p1 ≫ j1).op.toLoc).toFunctor.obj b.x :=
          (Cat.Hom.toNatIso (F.mapComp j1.op.toLoc p1.op.toLoc)).symm.app b.x
        have iso3 : (F.map (p1 ≫ j1).op.toLoc).toFunctor.obj b.x ≅
            (F.map (p2 ≫ i2).op.toLoc).toFunctor.obj b.x :=
          eqToIso (by rw [hcomp])
        have iso4 : (F.map (p2 ≫ i2).op.toLoc).toFunctor.obj b.x ≅
            (F.map p2.op.toLoc).toFunctor.obj ((F.map i2.op.toLoc).toFunctor.obj b.x) :=
          (Cat.Hom.toNatIso (F.mapComp i2.op.toLoc p2.op.toLoc)).app b.x
        have iso5 : (F.map p2.op.toLoc).toFunctor.obj ((F.map j2.op.toLoc).toFunctor.obj c.x) ≅
            (F.map (p2 ≫ j2).op.toLoc).toFunctor.obj c.x :=
          (Cat.Hom.toNatIso (F.mapComp j2.op.toLoc p2.op.toLoc)).symm.app c.x
        exact iso1 ≪≫ (F.map p1.op.toLoc).toFunctor.mapIso α1 ≪≫ iso2 ≪≫ iso3 ≪≫ iso4 ≪≫
          (F.map p2.op.toLoc).toFunctor.mapIso α2 ≪≫ iso5 }
  exact ⟨fun h => hEq.eqvGen_iff.mp (Quot.eqvGen_exact h), fun h => Quot.sound h⟩

private theorem pullScheme_iso {Z : StackInGroupoids.{u}} {T S : Scheme.{u}}
    (p : StackInGroupoids.Hom (schemeStack T) Z) (g : S ⟶ T) :
    Nonempty ((Z.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj
        ((p.app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T)))) ≅
      (p.app ⟨op S⟩).toFunctor.obj (ULift.up (Discrete.mk g))) := by
  have nat := (Cat.Hom.toNatIso (p.naturality g.op.toLoc)).symm.app
    (ULift.up (Discrete.mk (𝟙 T)))
  exact ⟨nat ≪≫ (p.app ⟨op S⟩).toFunctor.mapIso
    (eqToIso (by change ULift.up (Discrete.mk (g ≫ 𝟙 T)) = ULift.up (Discrete.mk g); rw [Category.comp_id]))⟩

private theorem ofScheme_comp {Z : StackInGroupoids.{u}} {S T : Scheme.{u}}
    (p : StackInGroupoids.Hom (schemeStack T) Z) (g : S ⟶ T) (s : S) :
    StackPoints.ofScheme p (g.base s) =
      Quot.mk _ ⟨Spec (S.residueField s), ⟨S.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩,
        (p.app ⟨op (Spec (S.residueField s))⟩).toFunctor.obj
          (ULift.up (Discrete.mk (S.fromSpecResidueField s ≫ g)))⟩ := by
  rw [StackPoints.ofScheme, StackPoints.ofObj]
  apply (stackPoints_eq_iff _ _).mpr
  let L := Spec (S.residueField s)
  have hL : IsSpecOfField L := ⟨S.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩
  let k : L ⟶ Spec (T.residueField (g.base s)) := Spec.map (g.residueFieldMap s)
  have hk : k ≫ T.fromSpecResidueField (g.base s) = S.fromSpecResidueField s ≫ g :=
    Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField g s
  obtain ⟨β⟩ := pullScheme_iso p (S.fromSpecResidueField s ≫ g)
  refine ⟨L, hL, k, 𝟙 L, ⟨?_⟩⟩
  let F := Z.toSchPseudofunctor
  have iso1 : (F.map k.op.toLoc).toFunctor.obj
        ((F.map (T.fromSpecResidueField (g.base s)).op.toLoc).toFunctor.obj
          ((p.app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T))))) ≅
      (F.map (k ≫ T.fromSpecResidueField (g.base s)).op.toLoc).toFunctor.obj
        ((p.app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T)))) :=
    (Cat.Hom.toNatIso (F.mapComp (T.fromSpecResidueField (g.base s)).op.toLoc k.op.toLoc)).symm.app _
  have iso2 : (F.map (k ≫ T.fromSpecResidueField (g.base s)).op.toLoc).toFunctor.obj
        ((p.app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T)))) ≅
      (F.map (S.fromSpecResidueField s ≫ g).op.toLoc).toFunctor.obj
        ((p.app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T)))) :=
    eqToIso (by rw [hk])
  have iso3 : (p.app ⟨op L⟩).toFunctor.obj
        (ULift.up (Discrete.mk (S.fromSpecResidueField s ≫ g))) ≅
      (F.map (𝟙 L).op.toLoc).toFunctor.obj
        ((p.app ⟨op L⟩).toFunctor.obj
          (ULift.up (Discrete.mk (S.fromSpecResidueField s ≫ g)))) :=
    (Cat.Hom.toNatIso (F.mapId ⟨op L⟩)).symm.app _
  exact iso1 ≪≫ iso2 ≪≫ β ≪≫ iso3

private theorem etale_ofScheme_isOpenMap {Z : StackInGroupoids.{u}} {U : Scheme.{u}}
    (a : StackInGroupoids.Hom (schemeStack U) Z)
    (ha : IsRepresentableWith (HoldsViaSome @Etale) a) :
    @IsOpenMap U (StackPoints Z) inferInstance (StackPoints.instTopologicalSpace Z)
      (StackPoints.ofScheme a) := by
  intro O hO
  show @IsOpen _ (StackPoints.instTopologicalSpace Z) (StackPoints.ofScheme a '' O)
  rw [StackPoints.instTopologicalSpace, isOpen_iSup_iff]
  intro T
  rw [isOpen_iSup_iff]
  intro t
  change IsOpen (StackPoints.ofScheme t ⁻¹' (StackPoints.ofScheme a '' O))
  obtain ⟨Rp, π, hq_et⟩ := ha.2.2 T t
  let q : π.U ⟶ T := yoneda.preimage (π.a ≫ Rp.toBase)
  let pU : π.U ⟶ U := yoneda.preimage (π.a ≫ Rp.toSource)
  have hEqSet : StackPoints.ofScheme t ⁻¹' (StackPoints.ofScheme a '' O) =
      q.base '' (pU.base ⁻¹' O) := by
    ext s
    constructor
    · rintro ⟨u, huO, hut⟩
      rw [StackPoints.ofScheme, StackPoints.ofObj, StackPoints.ofScheme, StackPoints.ofObj] at hut
      obtain ⟨L, hL, iU, jT, ⟨α0⟩⟩ := (stackPoints_eq_iff _ _).mp hut
      let aU : L ⟶ U := iU ≫ U.fromSpecResidueField u
      let aT : L ⟶ T := jT ≫ T.fromSpecResidueField s
      obtain ⟨βU⟩ := pullScheme_iso a aU
      obtain ⟨βT⟩ := pullScheme_iso t aT
      let F := Z.toSchPseudofunctor
      let α : (a.app ⟨op L⟩).toFunctor.obj (ULift.up (Discrete.mk aU)) ≅
          (t.app ⟨op L⟩).toFunctor.obj (ULift.up (Discrete.mk aT)) :=
        βU.symm ≪≫
          (Cat.Hom.toNatIso (F.mapComp (U.fromSpecResidueField u).op.toLoc iU.op.toLoc)).app _ ≪≫
          α0 ≪≫
          (Cat.Hom.toNatIso (F.mapComp (T.fromSpecResidueField s).op.toLoc jT.op.toLoc)).symm.app _ ≪≫
          βT
      let obj : Limits.CategoricalPullback (a.app ⟨op L⟩).toFunctor (t.app ⟨op L⟩).toFunctor :=
        Limits.CategoricalPullback.mk (ULift.up (Discrete.mk aU)) (ULift.up (Discrete.mk aT)) α
      have := Rp.isEquivalence (op L)
      let Ep := (Rp.equiv (op L)).asEquivalence
      let z : Rp.space.obj (op L) := (Ep.inverse.obj obj).down.as
      have hzBase : Rp.toBase.app (op L) z = aT :=
        hom_eq (yoneda.obj T) (Ep.counitIso.app obj).hom.snd
      have hzSrc : Rp.toSource.app (op L) z = aU :=
        hom_eq (yoneda.obj U) (Ep.counitIso.app obj).hom.fst
      let zHom : yoneda.obj L ⟶ Rp.space := yonedaEquiv.symm z
      let hr := π.isEtaleAtlas.relativelyRepresentable
      let Q : Scheme.{u} := hr.pullback zHom
      let rQ : Q ⟶ L := hr.snd zHom
      let rπ : Q ⟶ π.U := hr.fst' zHom
      have : Surjective rQ := π.isEtaleAtlas.surjective_snd zHom
      let l₀ : L := Classical.choice (isSpecOfField_subsingleton_nonempty hL).2
      obtain ⟨w, hw⟩ := (inferInstance : Surjective rQ).surj l₀
      have hcomm : yoneda.map rπ ≫ π.a = yoneda.map rQ ≫ zHom := (hr.isPullback' zHom).w
      have hcomm_z : (rπ ≫ pU) = rQ ≫ aU := by
        apply yoneda.map_injective
        rw [Functor.map_comp, Functor.map_comp]
        have h1 : yoneda.map pU = π.a ≫ Rp.toSource := yoneda.map_preimage _
        rw [h1, ← Category.assoc, hcomm, Category.assoc]
        congr 1
        apply yonedaEquiv.injective
        rw [yonedaEquiv_comp, Equiv.apply_symm_apply]
        exact hzSrc
      have hcomm_t : (rπ ≫ q) = rQ ≫ aT := by
        apply yoneda.map_injective
        rw [Functor.map_comp, Functor.map_comp]
        have h1 : yoneda.map q = π.a ≫ Rp.toBase := yoneda.map_preimage _
        rw [h1, ← Category.assoc, hcomm, Category.assoc]
        congr 1
        apply yonedaEquiv.injective
        rw [yonedaEquiv_comp, Equiv.apply_symm_apply]
        exact hzBase
      refine ⟨rπ.base w, ?_, ?_⟩
      · show pU.base (rπ.base w) ∈ O
        have h1 : pU.base (rπ.base w) = (rπ ≫ pU).base w := rfl
        rw [h1, hcomm_z]
        change aU.base (rQ.base w) ∈ O
        rw [hw]
        simpa [aU] using huO
      · have h1 : q.base (rπ.base w) = (rπ ≫ q).base w := rfl
        rw [h1, hcomm_t]
        change aT.base (rQ.base w) = s
        rw [hw]
        exact T.fromSpecResidueField_apply s (jT.base l₀)
    · rintro ⟨x, hxO, rfl⟩
      refine ⟨pU.base x, hxO, ?_⟩
      rw [ofScheme_comp a pU x, ofScheme_comp t q x]
      refine (stackPoints_eq_iff _ _).mpr ?_
      let L := Spec (π.U.residueField x)
      have hL : IsSpecOfField L := ⟨π.U.residueField x, Field.toIsField _, ⟨Iso.refl _⟩⟩
      let cx : L ⟶ π.U := π.U.fromSpecResidueField x
      let z0 : Rp.space.obj (op L) := π.a.app (op L) cx
      let obj := (Rp.equiv (op L)).obj (ULift.up (Discrete.mk z0))
      have hfst : pt (yoneda.obj U) obj.fst = cx ≫ pU := by
        have h1 : (π.a ≫ Rp.toSource).app (op L) cx = (yoneda.map pU).app (op L) cx := by
          simp [pU]
        exact h1
      have hsnd : pt (yoneda.obj T) obj.snd = cx ≫ q := by
        have h1 : (π.a ≫ Rp.toBase).app (op L) cx = (yoneda.map q).app (op L) cx := by
          simp [q]
        exact h1
      have hobjFst : obj.fst = ULift.up (Discrete.mk (cx ≫ pU)) := by
        apply (CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (P := yoneda.obj U) (op L)).injective
        exact hfst
      have hobjSnd : obj.snd = ULift.up (Discrete.mk (cx ≫ q)) := by
        apply (CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (P := yoneda.obj T) (op L)).injective
        exact hsnd
      refine ⟨L, hL, 𝟙 L, 𝟙 L, ⟨?_⟩⟩
      let F := Z.toSchPseudofunctor
      exact (Cat.Hom.toNatIso (F.mapId ⟨op L⟩)).app _ ≪≫
        eqToIso (by rw [← hobjFst]; rfl) ≪≫ obj.iso ≪≫ eqToIso (by rw [hobjSnd]; rfl) ≪≫
        (Cat.Hom.toNatIso (F.mapId ⟨op L⟩)).symm.app _
  rw [hEqSet]
  have : Etale q := hq_et
  exact q.isOpenMap _ (hO.preimage pU.continuous)

private theorem continuous_pointsMap {F G : SchemePresheaf.{u}} (φ : F ⟶ G) :
    Continuous (Points.map φ) := by
  refine continuous_iSup_dom.mpr fun U => continuous_iSup_dom.mpr fun u => ?_
  rw [continuous_coinduced_dom]
  have hcomp : Points.map φ ∘ (fun y : U => Points.map u (schemePoint U y)) =
      fun y : U => Points.map (u ≫ φ) (schemePoint U y) := by
    ext y
    exact (pointsMap_comp u φ (schemePoint U y)).symm
  rw [hcomp]
  exact continuous_iSup_rng (i := U) (continuous_iSup_rng (i := u ≫ φ) continuous_coinduced_rng)

private theorem schemePoint_isHomeomorph (T : Scheme.{u}) :
    IsHomeomorph (schemePoint T) := by
  have hcont : Continuous (schemePoint T) := by
    have h1 : schemePoint T = fun y : T => Points.map (𝟙 (yoneda.obj T)) (schemePoint T y) := by
      ext y; exact (pointsMap_id (yoneda.obj T) (schemePoint T y)).symm
    rw [h1]
    exact continuous_iSup_rng (i := T) (continuous_iSup_rng (i := 𝟙 _) continuous_coinduced_rng)
  have hinj : Function.Injective (schemePoint T) := by
    intro x y hxy
    have hEq : Equivalence (Points.Rel (F := yoneda.obj T)) :=
      { refl := fun a => ⟨a.S, a.isSpecOfField, 𝟙 a.S, 𝟙 a.S, by simp⟩
        symm := fun {a b} ⟨L, hL, i, j, h⟩ => ⟨L, hL, j, i, h.symm⟩
        trans := fun {a b c} ⟨L1, hL1, i1, j1, h1⟩ ⟨L2, hL2, i2, j2, h2⟩ => by
          let pt1 : L1 := Classical.choice (isSpecOfField_subsingleton_nonempty hL1).2
          let pt2 : L2 := Classical.choice (isSpecOfField_subsingleton_nonempty hL2).2
          have hpt : j1 pt1 = i2 pt2 :=
            @Subsingleton.elim _ (isSpecOfField_subsingleton_nonempty b.isSpecOfField).1 _ _
          obtain ⟨z, -, -⟩ :=
            Scheme.Pullback.exists_preimage_pullback (f := j1) (g := i2) pt1 pt2 hpt
          let P := Limits.pullback j1 i2
          let p1 : Spec (P.residueField z) ⟶ L1 :=
            P.fromSpecResidueField z ≫ Limits.pullback.fst j1 i2
          let p2 : Spec (P.residueField z) ⟶ L2 :=
            P.fromSpecResidueField z ≫ Limits.pullback.snd j1 i2
          have hcomp : p1 ≫ j1 = p2 ≫ i2 := by
            simp [p1, p2, Category.assoc, Limits.pullback.condition]
          refine ⟨Spec (P.residueField z),
            ⟨P.residueField z, Field.toIsField _, ⟨Iso.refl _⟩⟩, p1 ≫ i1, p2 ≫ j2, ?_⟩
          change (p1 ≫ i1) ≫ a.x = (p2 ≫ j2) ≫ c.x
          change i1 ≫ a.x = j1 ≫ b.x at h1
          change i2 ≫ b.x = j2 ≫ c.x at h2
          rw [Category.assoc, h1, ← Category.assoc, hcomp, Category.assoc, h2, ← Category.assoc] }
    obtain ⟨L, hL, i, j, h⟩ := hEq.eqvGen_iff.mp (Points.eqvGen_of_mk_eq hxy)
    let l₀ : L := Classical.choice (isSpecOfField_subsingleton_nonempty hL).2
    change i ≫ T.fromSpecResidueField x = j ≫ T.fromSpecResidueField y at h
    have h1 := congrArg (fun f : L ⟶ T => f.base l₀) h
    have hx : (i ≫ T.fromSpecResidueField x).base l₀ = x := T.fromSpecResidueField_apply x (i.base l₀)
    have hy : (j ≫ T.fromSpecResidueField y).base l₀ = y := T.fromSpecResidueField_apply y (j.base l₀)
    rw [← hx, ← hy]
    exact h1
  have hsurj : Function.Surjective (schemePoint T) := by
    intro p
    refine Points.ind (fun fp => ?_) p
    obtain ⟨K0, hK0, ⟨e⟩⟩ := fp.isSpecOfField
    let _ := hK0.toField
    let e' : fp.S ≅ Spec (CommRingCat.of K0) := e
    let s0 : fp.S := e'.inv default
    let φ : fp.S ⟶ T := fp.x
    refine ⟨φ.base s0, Points.sound ⟨Spec (fp.S.residueField s0),
      ⟨fp.S.residueField s0, Field.toIsField _, ⟨Iso.refl _⟩⟩,
      Spec.map (φ.residueFieldMap s0), fp.S.fromSpecResidueField s0, ?_⟩⟩
    exact Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField φ s0
  have hopen : IsOpenMap (schemePoint T) := by
    intro O hO
    rw [Points.instTopologicalSpace, isOpen_iSup_iff]
    intro U
    rw [isOpen_iSup_iff]
    intro u
    change IsOpen ((fun y : U => Points.map u (schemePoint U y)) ⁻¹' (schemePoint T '' O))
    let v : U ⟶ T := yoneda.preimage u
    have hpre : (fun y : U => Points.map u (schemePoint U y)) ⁻¹' (schemePoint T '' O) =
        v.base ⁻¹' O := by
      ext y
      have hu : u = yoneda.map v := (yoneda.map_preimage u).symm
      rw [Set.mem_preimage, hu, schemePoint_map]
      exact ⟨fun ⟨x, hxO, hxy⟩ => by show v.base y ∈ O; rw [← hinj hxy]; exact hxO,
        fun hy => ⟨v.base y, hy, rfl⟩⟩
    rw [hpre]
    exact hO.preimage v.continuous
  exact ⟨hcont, hopen, ⟨hinj, hsurj⟩⟩

/-- For a separated finite-type Deligne-Mumford stack `Y`, the locus of points of `Y` lying in
the image of an open `W i` of an etale chart `U i` is open, and its preimage under the point map
of any scheme mapping to `Y` is retrocompact. -/
@[blueprint "birational_alg_space.codimension_one_open.descent_open_locus"]
theorem birational_algSpace_codimension_one_open_descentOpenLocus
    {K : Type u} [Field K]
    (Y : StackOver (Spec (.of K)))
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (n : ℕ) {U : Fin n → Scheme.{u}}
    {a : ∀ i, StackInGroupoids.Hom (schemeStack (U i)) Y.X}
    {W : ∀ i, (U i).Opens}
    (ha_etale : ∀ i, IsRepresentableWith (HoldsViaSome @Etale) (a i))
    (hCover : ∀ y : StackPoints Y.X,
      ∃ i : Fin n, ∃ z : U i, StackPoints.ofScheme (a i) z = y) :
    @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology Y.X)
        {y : dmFiniteTypeProperStacks.points Y.X |
          ∃ i : Fin n, ∃ z : U i, z ∈ (W i).carrier ∧
            StackPoints.ofScheme (a i) z = y} ∧
    ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) Y.X),
      IsRetrocompact ((fun s : T =>
        dmFiniteTypeProperStacks.pointOfScheme Y.X T t s) ⁻¹'
        {y : dmFiniteTypeProperStacks.points Y.X |
          ∃ i : Fin n, ∃ z : U i, z ∈ (W i).carrier ∧
            StackPoints.ofScheme (a i) z = y}) := by
  have _ := hCover
  let : TopologicalSpace (dmFiniteTypeProperStacks.points Y.X) :=
    dmFiniteTypeProperStacks.pointsTopology Y.X
  let O : Set (dmFiniteTypeProperStacks.points Y.X) :=
    {y | ∃ i : Fin n, ∃ z : U i, z ∈ (W i).carrier ∧ StackPoints.ofScheme (a i) z = y}
  have hO_open : IsOpen O := by
    have hEq : O = ⋃ i : Fin n, StackPoints.ofScheme (a i) '' (W i).carrier := by
      ext y
      constructor
      · rintro ⟨i, z, hz, rfl⟩
        exact Set.mem_iUnion.mpr ⟨i, z, hz, rfl⟩
      · intro hy
        obtain ⟨i, z, hz, rfl⟩ := Set.mem_iUnion.mp hy
        exact ⟨i, z, hz, rfl⟩
    rw [hEq]
    exact isOpen_iUnion fun i => etale_ofScheme_isOpenMap (a i) (ha_etale i) (W i).carrier (W i).isOpen
  refine ⟨hO_open, ?_⟩
  intro T t
  -- Obtain a finite-type smooth atlas `A` of `Y`; `A.U` is Noetherian so `A⁻¹(O)` is compact open.
  obtain ⟨_, A, hqcA, hlftA⟩ := hY.2.2
  let fA : A.U ⟶ Spec (CommRingCat.of K) :=
    Y.str ((A.map.app (.mk (op A.U))).toFunctor.obj
      (show ULift.{u + 1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩))
  have : QuasiCompact fA := hqcA
  have : LocallyOfFiniteType fA := hlftA
  have hAcompact : CompactSpace A.U := by
    have h := (inferInstance : QuasiCompact fA).isCompact_preimage Set.univ isOpen_univ isCompact_univ
    simpa [← isCompact_univ_iff] using h
  have hAnoeth : IsLocallyNoetherian A.U := LocallyOfFiniteType.isLocallyNoetherian fA
  have : IsNoetherian A.U := ⟨⟩
  have hNoethA : TopologicalSpace.NoetherianSpace A.U := AlgebraicGeometry.IsNoetherian.noetherianSpace
  have hAcont : Continuous (StackPoints.ofScheme A.map) :=
    continuous_iSup_rng (i := A.U) (continuous_iSup_rng (i := A.map) continuous_coinduced_rng)
  have hAsurj : Function.Surjective (StackPoints.ofScheme A.map) :=
    (points_atlas_and_space_agreement.2 A).2.2
  let VA : Set A.U := StackPoints.ofScheme A.map ⁻¹' O
  have hVA_open : IsOpen VA := hO_open.preimage hAcont
  have hVA_comp : IsCompact VA := hNoethA.isCompact VA
  -- Helper: any compact open in a scheme is covered by finitely many affine opens inside it.
  have exists_fin_affine_cover : ∀ {Z : Scheme.{u}} {S : Set Z}, IsOpen S → IsCompact S →
      ∃ F : Finset Z.Opens, (∀ V ∈ F, IsAffineOpen V) ∧ (∀ V ∈ F, (V : Set Z) ⊆ S) ∧
        S = ⋃ V ∈ F, (V : Set Z) := by
    intro Z S hSopen hScomp
    have hpt : ∀ x ∈ S, ∃ V : Z.Opens, IsAffineOpen V ∧ x ∈ V ∧ (V : Set Z) ⊆ S := by
      intro x hx
      obtain ⟨V, hVa, hxV, hVS⟩ :=
        (TopologicalSpace.Opens.isBasis_iff_nbhd.mp Z.isBasis_affineOpens)
          (show x ∈ (⟨S, hSopen⟩ : Z.Opens) from hx)
      exact ⟨V, hVa, hxV, hVS⟩
    classical
    choose V hVa hxV hVS using hpt
    let I := {x : Z // x ∈ S}
    have hcov : S ⊆ ⋃ i : I, (V i.1 i.2 : Set Z) := fun x hx =>
      Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hxV x hx⟩
    obtain ⟨tFin, htFin⟩ := hScomp.elim_finite_subcover (fun i : I => (V i.1 i.2 : Set Z))
      (fun i => (V i.1 i.2).isOpen) hcov
    refine ⟨tFin.image (fun i => V i.1 i.2), ?_, ?_, ?_⟩
    · intro W hW
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hW
      exact hVa i.1 i.2
    · intro W hW
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hW
      exact hVS i.1 i.2
    · apply Set.Subset.antisymm
      · intro x hx
        obtain ⟨i, hi, hxV⟩ := Set.mem_iUnion₂.mp (htFin hx)
        exact Set.mem_iUnion₂.mpr ⟨V i.1 i.2, Finset.mem_image_of_mem _ hi, hxV⟩
      · refine Set.iUnion₂_subset fun W hW => ?_
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hW
        exact hVS i.1 i.2
  obtain ⟨FV, hFVa, hFVsub, hFVeq⟩ := exists_fin_affine_cover hVA_open hVA_comp
  -- Pairwise compact locus for an affine open `V ⊆ A.U` and an affine open `Uq ⊆ T`.
  have hPairCompact : ∀ (V : A.U.Opens) (_ : IsAffineOpen V) (Uq : T.Opens) (_ : IsAffineOpen Uq),
      IsCompact {s : T | s ∈ (Uq : Set T) ∧
        ∃ v ∈ (V : Set A.U), StackPoints.ofScheme A.map v = StackPoints.ofScheme t s} := by
    intro V hVa Uq hUqa
    have : IsAffine V.toScheme := hVa
    have : IsAffine Uq.toScheme := hUqa
    let fV : V.toScheme ⟶ Spec (CommRingCat.of K) := V.ι ≫ fA
    let fT : T ⟶ Spec (CommRingCat.of K) :=
      Y.str ((t.app (.mk (op T))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩))
    let fQ : Uq.toScheme ⟶ Spec (CommRingCat.of K) := Uq.ι ≫ fT
    let S : Scheme.{u} := Limits.pullback fV fQ
    have : IsAffine S := inferInstance
    let pV : S ⟶ V.toScheme := Limits.pullback.fst fV fQ
    let pQ : S ⟶ Uq.toScheme := Limits.pullback.snd fV fQ
    let aS : StackInGroupoids.Hom (schemeStack S) Y.X :=
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (pV ≫ V.ι))).vcomp A.map
    let bS : StackInGroupoids.Hom (schemeStack S) Y.X :=
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (pQ ≫ Uq.ι))).vcomp t
    have hstr_eq : Y.str ((aS.app (.mk (op S))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (S ⟶ S)) from ⟨⟨𝟙 S⟩⟩)) =
        Y.str ((bS.app (.mk (op S))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (S ⟶ S)) from ⟨⟨𝟙 S⟩⟩)) := by
      have hstr_map : ∀ {Z : Scheme.{u}} (c : StackInGroupoids.Hom (schemeStack Z) Y.X)
          (g : S ⟶ Z),
          Y.str ((((HodgeAtoms.Stack.ofPresheafHom (yoneda.map g)).vcomp c).app (.mk (op S))).toFunctor.obj
              (show ULift.{u + 1} (Discrete (S ⟶ S)) from ⟨⟨𝟙 S⟩⟩)) =
            g ≫ Y.str ((c.app (.mk (op Z))).toFunctor.obj
              (show ULift.{u + 1} (Discrete (Z ⟶ Z)) from ⟨⟨𝟙 Z⟩⟩)) := by
        intro Z c g
        have h1 : (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map g)).vcomp c).app (.mk (op S))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (S ⟶ S)) from ⟨⟨𝟙 S⟩⟩) =
            (c.app (.mk (op S))).toFunctor.obj (ULift.up (Discrete.mk g)) := by
          change (c.app (.mk (op S))).toFunctor.obj (ULift.up (Discrete.mk (𝟙 S ≫ g))) = _
          rw [Category.id_comp]
        rw [h1]
        obtain ⟨β⟩ := pullScheme_iso c g
        have hiso := (Y.toBase.app (.mk (op S))).toFunctor.mapIso β
        have hstr_eq1 : Y.str ((c.app (.mk (op S))).toFunctor.obj (ULift.up (Discrete.mk g))) =
            Y.str ((Y.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj
              ((c.app (.mk (op Z))).toFunctor.obj (ULift.up (Discrete.mk (𝟙 Z))))) :=
          (hom_eq (yoneda.obj (Spec (CommRingCat.of K))) hiso.hom).symm
        rw [hstr_eq1]
        have hnat := (Cat.Hom.toNatIso (Y.toBase.naturality g.op.toLoc)).app
          ((c.app (.mk (op Z))).toFunctor.obj (ULift.up (Discrete.mk (𝟙 Z))))
        exact hom_eq (yoneda.obj (Spec (CommRingCat.of K))) hnat.hom
      rw [hstr_map A.map (pV ≫ V.ι), hstr_map t (pQ ≫ Uq.ι), Category.assoc, Category.assoc]
      exact Limits.pullback.condition
    obtain ⟨R, -⟩ := (hY.2.1.1.diagonal S aS).2.2 S bS
    have hProp : IsProperHom R.isomToBase := hY.2.1.2 S aS bS hstr_eq R
    have hComp : CompactSpace (Points (Limits.pullback R.isomToBase (yoneda.map (𝟙 S)))) :=
      hProp.2.1.1 S inferInstance (𝟙 S)
    let φ : Limits.pullback R.isomToBase (yoneda.map (𝟙 S)) ⟶ yoneda.obj T :=
      Limits.pullback.snd R.isomToBase (yoneda.map (𝟙 S)) ≫ yoneda.map (pQ ≫ Uq.ι)
    have hRangeComp : IsCompact (Set.range (Points.map φ)) :=
      isCompact_range (continuous_pointsMap φ)
    have hHomeo := schemePoint_isHomeomorph T
    have hPreComp : IsCompact (schemePoint T ⁻¹' Set.range (Points.map φ)) := by
      have hsub : schemePoint T '' (schemePoint T ⁻¹' Set.range (Points.map φ)) =
          Set.range (Points.map φ) := Set.image_preimage_eq _ hHomeo.surjective
      rw [hHomeo.isInducing.isCompact_iff, hsub]
      exact hRangeComp
    have hPreEq : schemePoint T ⁻¹' Set.range (Points.map φ) =
        {s : T | s ∈ (Uq : Set T) ∧
          ∃ v ∈ (V : Set A.U), StackPoints.ofScheme A.map v = StackPoints.ofScheme t s} := by
      ext s
      constructor
      · rintro ⟨ptP, hptP⟩
        obtain ⟨fp, rfl⟩ := Points.exists_rep ptP
        obtain ⟨K0, hK0, ⟨eL⟩⟩ := fp.isSpecOfField
        let _ : Field K0 := hK0.toField
        let eL' : fp.S ≅ Spec (CommRingCat.of K0) := eL
        let l₀ : fp.S := eL'.inv default
        let zIsom : R.isomSpace.obj (op fp.S) :=
          (Limits.pullback.fst R.isomToBase (yoneda.map (𝟙 S))).app (op fp.S) fp.x
        let gS : fp.S ⟶ S :=
          (Limits.pullback.snd R.isomToBase (yoneda.map (𝟙 S))).app (op fp.S) fp.x
        have hgS_eq : R.isomToBase.app (op fp.S) zIsom = gS := by
          have hw := congrArg (fun η : _ ⟶ yoneda.obj S => η.app (op fp.S) fp.x)
            (Limits.pullback.condition (f := R.isomToBase) (g := yoneda.map (𝟙 S)))
          simpa [zIsom, gS] using hw
        let zR : R.space.obj (op fp.S) :=
          (Limits.equalizer.ι R.toSource R.toBase).app (op fp.S) zIsom
        have hz_eq : R.toSource.app (op fp.S) zR = R.toBase.app (op fp.S) zR := by
          have hw := congrArg (fun η : _ ⟶ yoneda.obj S => η.app (op fp.S) zIsom)
            (Limits.equalizer.condition R.toSource R.toBase)
          exact hw
        have hzBase : R.toBase.app (op fp.S) zR = gS := hgS_eq
        have hzSrc : R.toSource.app (op fp.S) zR = gS := hz_eq.trans hzBase
        -- Image point in `T` is `(gS ≫ pQ ≫ Uq.ι).base l₀`, which must equal `s`.
        have hs_eq : (gS ≫ pQ ≫ Uq.ι).base l₀ = s := by
          have h1 : Points.map φ (Points.mk fp) =
              schemePoint T ((gS ≫ pQ ≫ Uq.ι).base l₀) := by
            rw [Points.map_mk]
            symm
            exact Points.sound ⟨Spec (fp.S.residueField l₀),
              ⟨fp.S.residueField l₀, Field.toIsField _, ⟨Iso.refl _⟩⟩,
              Spec.map ((gS ≫ pQ ≫ Uq.ι).residueFieldMap l₀), fp.S.fromSpecResidueField l₀,
              Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField (gS ≫ pQ ≫ Uq.ι) l₀⟩
          exact hHomeo.injective (h1.symm.trans hptP)
        refine ⟨?_, (gS ≫ pV ≫ V.ι).base l₀, ?_, ?_⟩
        · rw [← hs_eq]
          rw [← Scheme.Opens.range_ι]
          exact ⟨(gS ≫ pQ).base l₀, rfl⟩
        · rw [← Scheme.Opens.range_ι]
          exact ⟨(gS ≫ pV).base l₀, rfl⟩
        · let obj := (R.equiv (op fp.S)).obj (ULift.up (Discrete.mk zR))
          have hobjFst : obj.fst = ULift.up (Discrete.mk gS) := by
            apply (CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (P := yoneda.obj S) (op fp.S)).injective
            exact hzSrc
          have hobjSnd : obj.snd = ULift.up (Discrete.mk gS) := by
            apply (CategoryTheory.Pseudofunctor.ofPresheaf.objEquiv.{u + 1} (P := yoneda.obj S) (op fp.S)).injective
            exact hzBase
          have hIso : (A.map.app ⟨op fp.S⟩).toFunctor.obj
                (show (schemeStack A.U).toSchPseudofunctor.obj ⟨op fp.S⟩ from
                  ULift.up (Discrete.mk (gS ≫ pV ≫ V.ι))) ≅
              (t.app ⟨op fp.S⟩).toFunctor.obj
                (show (schemeStack T).toSchPseudofunctor.obj ⟨op fp.S⟩ from
                  ULift.up (Discrete.mk (gS ≫ pQ ≫ Uq.ι))) :=
            eqToIso (by rw [hobjFst]; rfl) ≪≫ obj.iso ≪≫ eqToIso (by rw [hobjSnd]; rfl)
          rw [← hs_eq, ofScheme_comp A.map (gS ≫ pV ≫ V.ι) l₀, ofScheme_comp t (gS ≫ pQ ≫ Uq.ι) l₀]
          refine (stackPoints_eq_iff _ _).mpr ?_
          let L := Spec (fp.S.residueField l₀)
          have hL : IsSpecOfField L := ⟨fp.S.residueField l₀, Field.toIsField _, ⟨Iso.refl _⟩⟩
          let k0 : L ⟶ fp.S := fp.S.fromSpecResidueField l₀
          refine ⟨L, hL, 𝟙 L, 𝟙 L, ⟨?_⟩⟩
          let F := Y.X.toSchPseudofunctor
          have h1 : (A.map.app ⟨op L⟩).toFunctor.obj
                (show (schemeStack A.U).toSchPseudofunctor.obj ⟨op L⟩ from
                  ULift.up (Discrete.mk (k0 ≫ gS ≫ pV ≫ V.ι))) ≅
              (F.map k0.op.toLoc).toFunctor.obj
                ((A.map.app ⟨op fp.S⟩).toFunctor.obj
                  (show (schemeStack A.U).toSchPseudofunctor.obj ⟨op fp.S⟩ from
                    ULift.up (Discrete.mk (gS ≫ pV ≫ V.ι)))) :=
            (Cat.Hom.toNatIso (A.map.naturality k0.op.toLoc)).app
              (show (schemeStack A.U).toSchPseudofunctor.obj ⟨op fp.S⟩ from
                ULift.up (Discrete.mk (gS ≫ pV ≫ V.ι)))
          have h2 : (F.map k0.op.toLoc).toFunctor.obj
                ((t.app ⟨op fp.S⟩).toFunctor.obj
                  (show (schemeStack T).toSchPseudofunctor.obj ⟨op fp.S⟩ from
                    ULift.up (Discrete.mk (gS ≫ pQ ≫ Uq.ι)))) ≅
              (t.app ⟨op L⟩).toFunctor.obj
                (show (schemeStack T).toSchPseudofunctor.obj ⟨op L⟩ from
                  ULift.up (Discrete.mk (k0 ≫ gS ≫ pQ ≫ Uq.ι))) :=
            (Cat.Hom.toNatIso (t.naturality k0.op.toLoc)).symm.app
              (show (schemeStack T).toSchPseudofunctor.obj ⟨op fp.S⟩ from
                ULift.up (Discrete.mk (gS ≫ pQ ≫ Uq.ι)))
          exact (Cat.Hom.toNatIso (F.mapId ⟨op L⟩)).app _ ≪≫
            h1 ≪≫ (F.map k0.op.toLoc).toFunctor.mapIso hIso ≪≫ h2 ≪≫
            (Cat.Hom.toNatIso (F.mapId ⟨op L⟩)).symm.app _
      · rintro ⟨hsUq, v, hvV, hvEq⟩
        rw [StackPoints.ofScheme, StackPoints.ofObj, StackPoints.ofScheme, StackPoints.ofObj] at hvEq
        obtain ⟨L, hL, iA, jT, ⟨α0⟩⟩ := (stackPoints_eq_iff _ _).mp hvEq
        let aA : L ⟶ A.U := iA ≫ A.U.fromSpecResidueField v
        let aT : L ⟶ T := jT ≫ T.fromSpecResidueField s
        obtain ⟨βA⟩ := pullScheme_iso A.map aA
        obtain ⟨βT⟩ := pullScheme_iso t aT
        let F := Y.X.toSchPseudofunctor
        let α : (A.map.app ⟨op L⟩).toFunctor.obj (ULift.up (Discrete.mk aA)) ≅
            (t.app ⟨op L⟩).toFunctor.obj (ULift.up (Discrete.mk aT)) :=
          βA.symm ≪≫
            (Cat.Hom.toNatIso (F.mapComp (A.U.fromSpecResidueField v).op.toLoc iA.op.toLoc)).app _ ≪≫
            α0 ≪≫
            (Cat.Hom.toNatIso (F.mapComp (T.fromSpecResidueField s).op.toLoc jT.op.toLoc)).symm.app _ ≪≫
            βT
        have haA_sub : Set.range aA.base ⊆ Set.range V.ι.base := by
          rw [Scheme.Opens.range_ι]
          rintro _ ⟨l, rfl⟩
          have : aA.base l = v := A.U.fromSpecResidueField_apply v (iA.base l)
          exact this ▸ hvV
        have haT_sub : Set.range aT.base ⊆ Set.range Uq.ι.base := by
          rw [Scheme.Opens.range_ι]
          rintro _ ⟨l, rfl⟩
          have : aT.base l = s := T.fromSpecResidueField_apply s (jT.base l)
          exact this ▸ hsUq
        let gV : L ⟶ V.toScheme := IsOpenImmersion.lift V.ι aA haA_sub
        let gQ : L ⟶ Uq.toScheme := IsOpenImmersion.lift Uq.ι aT haT_sub
        have hgV : gV ≫ V.ι = aA := IsOpenImmersion.lift_fac V.ι aA haA_sub
        have hgQ : gQ ≫ Uq.ι = aT := IsOpenImmersion.lift_fac Uq.ι aT haT_sub
        have hstr_comm : gV ≫ fV = gQ ≫ fQ := by
          have h1 : Y.str ((A.map.app ⟨op L⟩).toFunctor.obj (ULift.up (Discrete.mk aA))) =
              aA ≫ fA := by
            have h1a := hom_eq (yoneda.obj (Spec (CommRingCat.of K)))
              ((Y.toBase.app ⟨op L⟩).toFunctor.mapIso βA).hom
            have h1b := hom_eq (yoneda.obj (Spec (CommRingCat.of K)))
              ((Cat.Hom.toNatIso (Y.toBase.naturality aA.op.toLoc)).app
                ((A.map.app ⟨op A.U⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 A.U))))).hom
            exact h1a.symm.trans h1b
          have h2 : Y.str ((t.app ⟨op L⟩).toFunctor.obj (ULift.up (Discrete.mk aT))) =
              aT ≫ fT := by
            have h2a := hom_eq (yoneda.obj (Spec (CommRingCat.of K)))
              ((Y.toBase.app ⟨op L⟩).toFunctor.mapIso βT).hom
            have h2b := hom_eq (yoneda.obj (Spec (CommRingCat.of K)))
              ((Cat.Hom.toNatIso (Y.toBase.naturality aT.op.toLoc)).app
                ((t.app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T))))).hom
            exact h2a.symm.trans h2b
          have h12 : Y.str ((A.map.app ⟨op L⟩).toFunctor.obj (ULift.up (Discrete.mk aA))) =
              Y.str ((t.app ⟨op L⟩).toFunctor.obj (ULift.up (Discrete.mk aT))) :=
            hom_eq (yoneda.obj (Spec (CommRingCat.of K)))
              ((Y.toBase.app ⟨op L⟩).toFunctor.mapIso α).hom
          show gV ≫ V.ι ≫ fA = gQ ≫ Uq.ι ≫ fT
          rw [← Category.assoc, hgV, ← Category.assoc, hgQ, ← h1, ← h2, h12]
        let gS : L ⟶ S := Limits.pullback.lift gV gQ hstr_comm
        have hgS_V : gS ≫ pV ≫ V.ι = aA := by
          rw [← Category.assoc, Limits.pullback.lift_fst, hgV]
        have hgS_Q : gS ≫ pQ ≫ Uq.ι = aT := by
          rw [← Category.assoc, Limits.pullback.lift_snd, hgQ]
        let αS : (aS.app ⟨op L⟩).toFunctor.obj (ULift.up (Discrete.mk gS)) ≅
            (bS.app ⟨op L⟩).toFunctor.obj (ULift.up (Discrete.mk gS)) :=
          eqToIso (by
            change (A.map.app ⟨op L⟩).toFunctor.obj (ULift.up (Discrete.mk (gS ≫ pV ≫ V.ι))) =
              (A.map.app ⟨op L⟩).toFunctor.obj (ULift.up (Discrete.mk aA))
            rw [hgS_V]) ≪≫ α ≪≫ eqToIso (by
            change (t.app ⟨op L⟩).toFunctor.obj (ULift.up (Discrete.mk aT)) =
              (t.app ⟨op L⟩).toFunctor.obj (ULift.up (Discrete.mk (gS ≫ pQ ≫ Uq.ι)))
            rw [hgS_Q])
        let obj : Limits.CategoricalPullback (aS.app ⟨op L⟩).toFunctor (bS.app ⟨op L⟩).toFunctor :=
          Limits.CategoricalPullback.mk (ULift.up (Discrete.mk gS)) (ULift.up (Discrete.mk gS)) αS
        have := R.isEquivalence (op L)
        let ER := (R.equiv (op L)).asEquivalence
        let zR : R.space.obj (op L) := (ER.inverse.obj obj).down.as
        have hzSrc : R.toSource.app (op L) zR = gS :=
          hom_eq (yoneda.obj S) (ER.counitIso.app obj).hom.fst
        have hzBase : R.toBase.app (op L) zR = gS :=
          hom_eq (yoneda.obj S) (ER.counitIso.app obj).hom.snd
        -- Lift `zR` to `R.isomSpace = equalizer R.toSource R.toBase`, then to `pullback R.isomToBase (yoneda.map (𝟙 S))`!
        let zHom : yoneda.obj L ⟶ R.space := yonedaEquiv.symm zR
        have hzEq : zHom ≫ R.toSource = zHom ≫ R.toBase := by
          apply yonedaEquiv.injective
          rw [yonedaEquiv_comp, yonedaEquiv_comp, Equiv.apply_symm_apply, hzSrc, hzBase]
        let zIsomHom : yoneda.obj L ⟶ Limits.equalizer R.toSource R.toBase :=
          Limits.equalizer.lift zHom hzEq
        let zIsomHom' : yoneda.obj L ⟶ R.isomSpace := zIsomHom
        have hzIsomBase : zIsomHom' ≫ R.isomToBase = yoneda.map gS ≫ yoneda.map (𝟙 S) := by
          change zIsomHom ≫ (Limits.equalizer.ι R.toSource R.toBase ≫ R.toBase) = _
          rw [← Category.assoc, Limits.equalizer.lift_ι]
          apply yonedaEquiv.injective
          rw [yonedaEquiv_comp, Equiv.apply_symm_apply, hzBase]
          simp [yonedaEquiv]
        let zPbHom : yoneda.obj L ⟶ Limits.pullback R.isomToBase (yoneda.map (𝟙 S)) :=
          Limits.pullback.lift zIsomHom' (yoneda.map gS) hzIsomBase
        let ptP : Points (Limits.pullback R.isomToBase (yoneda.map (𝟙 S))) :=
          Points.mk ⟨L, hL, zPbHom.app (op L) (𝟙 L)⟩
        refine ⟨ptP, ?_⟩
        rw [Points.map_mk]
        have hφ_eq : φ.app (op L) (zPbHom.app (op L) (𝟙 L)) = aT := by
          change (zPbHom ≫ φ).app (op L) (𝟙 L) = aT
          have h1 : zPbHom ≫ φ = yoneda.map (gS ≫ pQ ≫ Uq.ι) := by
            dsimp only [φ, zPbHom]
            rw [← Category.assoc, Limits.pullback.lift_snd, ← Functor.map_comp]
          rw [h1, hgS_Q]
          exact Category.id_comp aT
        change Points.mk ⟨L, hL, φ.app (op L) (zPbHom.app (op L) (𝟙 L))⟩ = schemePoint T s
        rw [hφ_eq]
        exact Points.sound ⟨L, hL, 𝟙 L, jT, by simp [aT]⟩
    rw [← hPreEq]
    exact hPreComp
  -- Now prove `IsRetrocompact`: for any compact open `Q ⊆ T`, `(t⁻¹ O) ∩ Q` is a finite union of
  -- pairwise compact sets!
  intro Q hQcomp hQopen
  obtain ⟨FQ, hFQa, hFQsub, hFQeq⟩ := exists_fin_affine_cover hQopen hQcomp
  have hUnion : ((fun s : T => dmFiniteTypeProperStacks.pointOfScheme Y.X T t s) ⁻¹' O) ∩ Q =
      ⋃ V ∈ FV, ⋃ Uq ∈ FQ, {s : T | s ∈ (Uq : Set T) ∧
        ∃ v ∈ (V : Set A.U), StackPoints.ofScheme A.map v = StackPoints.ofScheme t s} := by
    ext s
    constructor
    · rintro ⟨hsO, hsQ⟩
      have hsQ' : s ∈ ⋃ Uq ∈ FQ, (Uq : Set T) := hFQeq ▸ hsQ
      obtain ⟨Uq, hUqFQ, hsUq⟩ := Set.mem_iUnion₂.mp hsQ'
      obtain ⟨v, hv⟩ := hAsurj (StackPoints.ofScheme t s)
      have hvVA : v ∈ VA := by
        show StackPoints.ofScheme A.map v ∈ O
        rw [hv]; exact hsO
      have hvVA' : v ∈ ⋃ V ∈ FV, (V : Set A.U) := hFVeq ▸ hvVA
      obtain ⟨V, hVFV, hvV⟩ := Set.mem_iUnion₂.mp hvVA'
      exact Set.mem_iUnion₂.mpr ⟨V, hVFV, Set.mem_iUnion₂.mpr ⟨Uq, hUqFQ, hsUq, v, hvV, hv⟩⟩
    · intro hs
      obtain ⟨V, hVFV, h2⟩ := Set.mem_iUnion₂.mp hs
      obtain ⟨Uq, hUqFQ, hsUq, v, hvV, hvEq⟩ := Set.mem_iUnion₂.mp h2
      refine ⟨?_, hFQsub Uq hUqFQ hsUq⟩
      show StackPoints.ofScheme t s ∈ O
      rw [← hvEq]
      exact hFVsub V hVFV hvV
  rw [hUnion]
  exact FV.isCompact_biUnion fun V hVFV =>
    FQ.isCompact_biUnion fun Uq hUqFQ =>
      hPairCompact V (hFVa V hVFV) Uq (hFQa Uq hUqFQ)

end HodgeAtoms.Stack
