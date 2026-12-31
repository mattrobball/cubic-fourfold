module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_pull_sections.api
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_tensor_transport
import all HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_pair_basis
import all HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_tensor_transport
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized_cone.flat_sections.moduleMap_of_coverDense
import Mathlib.Tactic.Choose

public noncomputable section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms

variable {X Y Z : StackInGroupoids.{0}} {B : SchPseudofunctor.{0}}

set_option backward.isDefEq.respectTransparency false in
/-- Contravariant maps on affine test sections for classifying cells, compatible with restrictions, scalars, composition and pullback along section pairs. -/
structure FrameSectionTransport
    (hX : IsDeligneMumford X) (z : X.toSchPseudofunctor ⟶ B)
    (F : DifferentialStackModules X) where
  map : ∀ {Y : StackInGroupoids.{0}} (hY : IsDeligneMumford Y) (i j : StackInGroupoids.Hom Y X)
    (_α : Quiver.Hom (V := Y.toSchPseudofunctor ⟶ B) (i.vcomp z) (j.vcomp z))
    (V : FrameSchemeChart Y) (_hi : frameHasSectionPair hX hY i V)
    (_hj : frameHasSectionPair hX hY j V),
    (((dmModulePullback j hX hY).obj F).val.obj (op V.obj) →+
      ((dmModulePullback i hX hY).obj F).val.obj (op V.obj))
  restrict : ∀ {Y : StackInGroupoids.{0}} (hY : IsDeligneMumford Y) (i j : StackInGroupoids.Hom Y X)
    (α : Quiver.Hom (V := Y.toSchPseudofunctor ⟶ B) (i.vcomp z) (j.vcomp z))
    (V : FrameSchemeChart Y) (hi : frameHasSectionPair hX hY i V)
    (hj : frameHasSectionPair hX hY j V)
    (W : FrameSchemeChart Y) (hi' : frameHasSectionPair hX hY i W)
    (hj' : frameHasSectionPair hX hY j W) (f : W.obj ⟶ V.obj) x,
    map hY i j α W hi' hj' (((dmModulePullback j hX hY).obj F).val.map f.op x) =
      ((dmModulePullback i hX hY).obj F).val.map f.op (map hY i j α V hi hj x)
  smul : ∀ {Y : StackInGroupoids.{0}} (hY : IsDeligneMumford Y) (i j : StackInGroupoids.Hom Y X)
    (α : Quiver.Hom (V := Y.toSchPseudofunctor ⟶ B) (i.vcomp z) (j.vcomp z))
    (V : FrameSchemeChart Y) (hi : frameHasSectionPair hX hY i V)
    (hj : frameHasSectionPair hX hY j V) (r : (ringCatSheaf
      (structureSheafCommRing Y.toSchPseudofunctor)).obj.obj (op V.obj)) x,
    map hY i j α V hi hj (r • x) = r • map hY i j α V hi hj x
  id : ∀ {Y : StackInGroupoids.{0}} (hY : IsDeligneMumford Y)
    (i : StackInGroupoids.Hom Y X) (V : FrameSchemeChart Y)
    (hi : frameHasSectionPair hX hY i V) x, map hY i i (𝟙 _) V hi hi x = x
  comp : ∀ {Y : StackInGroupoids.{0}} (hY : IsDeligneMumford Y)
    (i j k : StackInGroupoids.Hom Y X)
    (α : Quiver.Hom (V := Y.toSchPseudofunctor ⟶ B) (i.vcomp z) (j.vcomp z))
    (β : Quiver.Hom (V := Y.toSchPseudofunctor ⟶ B) (j.vcomp z) (k.vcomp z))
    (V : FrameSchemeChart Y) (hi : frameHasSectionPair hX hY i V)
    (hj : frameHasSectionPair hX hY j V) (hk : frameHasSectionPair hX hY k V) x,
    map hY i k (α ≫ β) V hi hk x = map hY i j α V hi hj (map hY j k β V hj hk x)
  pull : ∀ {Y Z : StackInGroupoids.{0}} (hY : IsDeligneMumford Y) (hZ : IsDeligneMumford Z)
    (s : StackInGroupoids.Hom Z Y) (i j : StackInGroupoids.Hom Y X)
    (α : Quiver.Hom (V := Y.toSchPseudofunctor ⟶ B) (i.vcomp z) (j.vcomp z))
    (V : FrameSchemeChart Y) (hi : frameHasSectionPair hX hY i V)
    (hj : frameHasSectionPair hX hY j V)
    (W : FrameSchemeChart Z) (hi' : frameHasSectionPair hX hZ (s.vcomp i) W)
    (hj' : frameHasSectionPair hX hZ (s.vcomp j) W)
    (t : (sectionPairPresheaf s V.obj hY hZ).obj (op W.obj)) x,
    frameSectionIterated hX hY hZ i s F V W t (map hY i j α V hi hj x) =
      map hZ (s.vcomp i) (s.vcomp j) (eqToHom (strongTrans_vcomp_assoc s i z) ≫ frameWhisker s α ≫
          eqToHom (strongTrans_vcomp_assoc s j z).symm) W hi' hj'
        (frameSectionIterated hX hY hZ j s F V W t x)

variable {hX : IsDeligneMumford X} {z : X.toSchPseudofunctor ⟶ B}
    {F : DifferentialStackModules X} (d : FrameSectionTransport hX z F)

set_option backward.isDefEq.respectTransparency false in
/-- Compatible transport on simultaneous affine charts determines a module map between pullbacks. -/
theorem frameGlueTransportMap
    (hY : IsDeligneMumford Y) (i j : StackInGroupoids.Hom Y X)
    (α : Quiver.Hom (V := Y.toSchPseudofunctor ⟶ B) (i.vcomp z) (j.vcomp z)) :
    ∃ f : (dmModulePullback j hX hY).obj F ⟶ (dmModulePullback i hX hY).obj F,
      ∀ (V : FrameSchemeChart Y) (hi : frameHasSectionPair hX hY i V)
    (hj : frameHasSectionPair hX hY j V) x,
        f.val.app (op V.obj) x = d.map hY i j α V hi hj x := by
  let I := {V : FrameSchemeChart Y // frameHasSectionPair hX hY i V ∧ frameHasSectionPair hX hY j V}
  let U (w : I) := w.val.obj
  have : (inducedFunctor U).IsCoverDense (etaleTopology Y.toSchPseudofunctor) :=
    frameDenseTwoPairs hX hY i j
  let M := (dmModulePullback j hX hY).obj F
  let N := (dmModulePullback i hX hY).obj F
  obtain ⟨f,hf⟩ := exists_moduleMap_of_coverDense (inducedFunctor U) M.val N.val N.isSheaf
    (fun w => d.map hY i j α w.val w.property.1 w.property.2)
    (fun {w v} t x => d.restrict hY i j α w.val w.property.1 w.property.2
      v.val v.property.1 v.property.2 t.hom x)
    (fun w => d.smul hY i j α w.val w.property.1 w.property.2)
  exact ⟨⟨f⟩,fun V hi hj x => hf ⟨V,hi,hj⟩ x⟩

set_option backward.isDefEq.respectTransparency false in
/-- For quasi-coherent coefficients, glued transport commutes with base change because iterated sections generate the composite pullback. -/
theorem frameTransportSectionPull
    (hF : F.IsQuasicoherent) (hY : IsDeligneMumford Y) (hZ : IsDeligneMumford Z)
    (s : StackInGroupoids.Hom Z Y) (i j : StackInGroupoids.Hom Y X)
    (α : Quiver.Hom (V := Y.toSchPseudofunctor ⟶ B) (i.vcomp z) (j.vcomp z))
    (f : (dmModulePullback j hX hY).obj F ⟶ (dmModulePullback i hX hY).obj F)
    (g : (dmModulePullback (s.vcomp j) hX hZ).obj F ⟶ (dmModulePullback (s.vcomp i) hX hZ).obj F)
    (hf : ∀ (V : FrameSchemeChart Y) (hi : frameHasSectionPair hX hY i V)
    (hj : frameHasSectionPair hX hY j V) x, f.val.app (op V.obj) x = d.map hY i j α V hi hj x)
    (hg : ∀ (W : FrameSchemeChart Z) (hi' : frameHasSectionPair hX hZ (s.vcomp i) W)
      (hj' : frameHasSectionPair hX hZ (s.vcomp j) W) x, g.val.app (op W.obj) x =
        d.map hZ (s.vcomp i) (s.vcomp j) (eqToHom (strongTrans_vcomp_assoc s i z) ≫ frameWhisker s α ≫
          eqToHom (strongTrans_vcomp_assoc s j z).symm) W hi' hj' x) :
    dmModulePullbackHom s hZ hY hX f = g := by
  have dense := frameDenseSectionPairs hY hZ s _ _ (frameDenseTwoPairs hX hY i j)
    (frameSchemeChartsDense Z)
  apply frameDenseSectionExt (J := etaleTopology Z.toSchPseudofunctor)
    (fun W : {W : FrameSchemeChart Z // ∃ V : {V : FrameSchemeChart Y //
      frameHasSectionPair hX hY i V ∧ frameHasSectionPair hX hY j V},
      Nonempty ((sectionPairPresheaf s V.val.obj hY hZ).obj (op W.obj))} => W.val.obj)
  rintro ⟨W,⟨⟨V,hi,hj⟩,⟨t⟩⟩⟩
  obtain ⟨U,⟨p⟩⟩ := hj
  obtain ⟨U',⟨q⟩⟩ := hi
  have hi : frameHasSectionPair hX hY i V := ⟨U',⟨q⟩⟩
  have hj : frameHasSectionPair hX hY j V := ⟨U,⟨p⟩⟩
  have hi' : frameHasSectionPair hX hZ (s.vcomp i) W :=
    ⟨U',⟨etaleCompositeSectionPair i s hX hY hZ U'.obj V.obj W.obj q t⟩⟩
  let r := etaleCompositeSectionPair j s hX hY hZ U.obj V.obj W.obj p t
  have hj' : frameHasSectionPair hX hZ (s.vcomp j) W := ⟨U,⟨r⟩⟩
  apply framePullbackAffineExt hX hZ (s.vcomp j) hF _ _ U W r
  intro x
  dsimp only [r]
  rw [← frameSectionPullbackComp hX hY hZ j s F U V W p t x,
    frameSectionPullbackHom, hf V hi hj, hg W hi' hj']
  exact d.pull hY hZ s i j α V hi hj W hi' hj' t _

set_option backward.isDefEq.respectTransparency false in
/-- Cartesian transport on affine sections of a quasi-coherent module glues to transport on all the module pullbacks. -/
theorem frameTransportOfSections
    (hF : F.IsQuasicoherent) :
    ∃ c : FrameCartesianTransport hX z F, ∀ {Y : StackInGroupoids.{0}} (hY : IsDeligneMumford Y) (i j : StackInGroupoids.Hom Y X)
    (α : Quiver.Hom (V := Y.toSchPseudofunctor ⟶ B) (i.vcomp z) (j.vcomp z))
      (V : FrameSchemeChart Y) (hi : frameHasSectionPair hX hY i V)
    (hj : frameHasSectionPair hX hY j V) x,
      (c.map hY i j α).val.app (op V.obj) x = d.map hY i j α V hi hj x := by
  choose f hf using fun (Y : StackInGroupoids.{0}) hY i j α =>
    frameGlueTransportMap d (Y := Y) hY i j α
  refine ⟨⟨fun {Y} => f Y,?_,?_,?_⟩,fun {Y} => hf Y⟩
  · intro Y hY i
    have dense := frameDenseTwoPairs hX hY i i
    apply frameDenseSectionExt (fun W : {V : FrameSchemeChart Y //
      frameHasSectionPair hX hY i V ∧ frameHasSectionPair hX hY i V} => W.val.obj)
    rintro ⟨V,hi,_⟩ x
    exact (hf Y hY i i (𝟙 _) V hi hi x).trans (d.id hY i V hi x)
  · intro Y hY i j k α β
    have dense := frameDenseThreePairs hX hY i j k
    apply frameDenseSectionExt (fun W : {V : FrameSchemeChart Y //
      frameHasSectionPair hX hY i V ∧ frameHasSectionPair hX hY j V ∧ frameHasSectionPair hX hY k V} =>
        W.val.obj)
    rintro ⟨V,hi,hj,hk⟩ x
    change (f Y hY i k (α ≫ β)).val.app (op V.obj) x =
      (f Y hY i j α).val.app (op V.obj) ((f Y hY j k β).val.app (op V.obj) x)
    rw [hf Y hY i k _ V hi hk,hf Y hY i j _ V hi hj,hf Y hY j k _ V hj hk]
    exact d.comp hY i j k α β V hi hj hk x
  · intro Y Z hY hZ s i j α
    exact frameTransportSectionPull d hF hY hZ s i j α _ _ (hf Y hY i j α) (hf Z hZ _ _ _)

set_option backward.isDefEq.respectTransparency false in
/-- A module map intertwines transports on sections if its pullbacks commute with the specified maps on each simultaneous affine chart. -/
def FrameSectionTransportMorphism
    {G : DifferentialStackModules X} (e : FrameSectionTransport hX z G) (u : F ⟶ G) : Prop :=
  ∀ {Y : StackInGroupoids.{0}} (hY : IsDeligneMumford Y) (i j : StackInGroupoids.Hom Y X)
    (α : Quiver.Hom (V := Y.toSchPseudofunctor ⟶ B) (i.vcomp z) (j.vcomp z))
    (V : FrameSchemeChart Y) (hi : frameHasSectionPair hX hY i V)
    (hj : frameHasSectionPair hX hY j V) x,
    e.map hY i j α V hi hj (((dmModulePullback j hX hY).map u).val.app (op V.obj) x) =
      ((dmModulePullback i hX hY).map u).val.app (op V.obj) (d.map hY i j α V hi hj x)

set_option backward.isDefEq.respectTransparency false in
/-- Intertwining the section transports on simultaneous affine charts implies intertwining the induced module transports. -/
theorem frameTransportOfSectionMorphism
    {G : DifferentialStackModules X} (e : FrameSectionTransport hX z G)
    (c : FrameCartesianTransport hX z F) (b : FrameCartesianTransport hX z G)
    (hc : ∀ {Y : StackInGroupoids.{0}} (hY : IsDeligneMumford Y) (i j : StackInGroupoids.Hom Y X)
    (α : Quiver.Hom (V := Y.toSchPseudofunctor ⟶ B) (i.vcomp z) (j.vcomp z))
      (V : FrameSchemeChart Y) (hi : frameHasSectionPair hX hY i V)
    (hj : frameHasSectionPair hX hY j V) x, (c.map hY i j α).val.app (op V.obj) x = d.map hY i j α V hi hj x)
    (hb : ∀ {Y : StackInGroupoids.{0}} (hY : IsDeligneMumford Y) (i j : StackInGroupoids.Hom Y X)
    (α : Quiver.Hom (V := Y.toSchPseudofunctor ⟶ B) (i.vcomp z) (j.vcomp z))
      (V : FrameSchemeChart Y) (hi : frameHasSectionPair hX hY i V)
    (hj : frameHasSectionPair hX hY j V) x, (b.map hY i j α).val.app (op V.obj) x = e.map hY i j α V hi hj x)
    (u : F ⟶ G) (hu : FrameSectionTransportMorphism d e u) :
    FrameTransportMorphism c b u := by
  intro Y hY i j α
  have dense := frameDenseTwoPairs hX hY i j
  apply frameDenseSectionExt (fun W : {V : FrameSchemeChart Y //
    frameHasSectionPair hX hY i V ∧ frameHasSectionPair hX hY j V} => W.val.obj)
  rintro ⟨V,hi,hj⟩ x
  change (b.map hY i j α).val.app (op V.obj)
      (((dmModulePullback j hX hY).map u).val.app (op V.obj) x) =
    ((dmModulePullback i hX hY).map u).val.app (op V.obj) ((c.map hY i j α).val.app (op V.obj) x)
  rw [hb hY i j α V hi hj,hc hY i j α V hi hj]
  exact hu hY i j α V hi hj x

end HodgeAtoms
