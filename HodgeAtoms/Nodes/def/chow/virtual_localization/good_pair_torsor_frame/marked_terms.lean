module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.good_pair_principal_projection
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.module.api
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.triple
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.presented.api
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent_public.PresentationSquare.api
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.term_common.source.modules
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.lift
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.compatible.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.marking.api
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.term_common.source.descend

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans MonObj
namespace HodgeAtoms
attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- Two compatible module markings of the terms of a two-term presentation
descend to a differential between the descended bundles whose derived
pullback isomorphism, composed with the presentation isomorphism, carries
the specified derived action marking. -/
theorem torsorMarking_of_marked_terms
    {S : Scheme.{0}} {G : Over S} [GrpObj G] {X : StackOver S}
    {P Z : StackInGroupoids.{0}} (c : StackInGroupoids.Hom P Z)
    (p : StackInGroupoids.Hom P X.X)
    (act : DmStackGroupAction (G := G) X.X X.toBase)
    (O : DmTorsorActionOverlap c p act)
    (hX : IsDeligneMumford X.X) (hP : IsDeligneMumford P)
    (hZ : IsDeligneMumford Z) (hGX : IsDeligneMumford (groupSchemeActionProduct G X).X)
    (K : DerivedCategory (DifferentialStackModules X.X))
    (A : GlobalTwoTermPresentation X.X hX K)
    (lin : EquivariantTwoTermLinearization S G hX act K A hGX)
    (desc : EquivariantActionGroupoidDescent S G hX act K hGX (smallEtaleHasDerivedCategory _)
      lin.hTriple (smallEtaleHasDerivedCategory _))
    (hs : lin.PresentationSquare S G hX (smallEtaleHasDerivedCategory _) desc)
    (hc : IsRepresentableWith (fun _ _ _ => True) c)
    {U : Scheme.{0}} (l : StackInGroupoids.Hom (schemeStack U) P)
    (he : IsRepresentableWith (HoldsViaSome @Etale) (l.vcomp c))
    (hu : IsRepresentableWith (HoldsViaSome @Surjective) (l.vcomp c))
    (N M : DifferentialStackModules Z)
    (hl : SheafOfModules.isFiniteLocallyFree (ringCatSheaf (structureSheafCommRing Z.toSchPseudofunctor)) N)
    (hr : SheafOfModules.isFiniteLocallyFree (ringCatSheaf (structureSheafCommRing Z.toSchPseudofunctor)) M)
    (n : (dmModulePullback c hZ hP).obj N ≅ (dmModulePullback p hX hP).obj A.neg)
    (m : (dmModulePullback c hZ hP).obj M ≅ (dmModulePullback p hX hP).obj A.zero)
    (hn : DmTorsorModuleMarking c p act O hX hP hZ hGX n.hom lin.linNeg.lin)
    (hz : DmTorsorModuleMarking c p act O hX hP hZ hGX m.hom lin.linZero.lin) :
    ∃ (d : N ⟶ M) (j : (dmStackDerivedPullback c hZ hP).obj
          (DerivedCategory.Q.obj (HomologicalComplex.double (c := ComplexShape.up ℤ)
            (i₀ := -1) (i₁ := 0) d (by decide))) ≅ (dmStackDerivedPullback p hX hP).obj K),
      DmEquivariantTorsorObjectMarking c p act O hX hP hZ hGX lin.hTriple j desc := by
  -- The composite of the negative marking with the differential is marked by
  -- the degree-zero linearization.
  have hw : DmTorsorModuleMarking c p act O hX hP hZ hGX
      (n.hom ≫ (dmModulePullback p hX hP).map A.differential) lin.linZero.lin :=
    DmTorsorModuleMarking_comp c p act O hX hP hZ hGX n.hom A.differential
      lin.linNeg.lin lin.linZero.lin hn lin.lin_differential
  -- The marking equations of the composite and of the degree-zero marking on
  -- the kernel pair of the cover.
  let R := twoFibreProductStack c c
  let hR : IsDeligneMumford R := dmStackFibreProduct_isDeligneMumford c c hP hZ hP
  let a : StackInGroupoids.Hom R P := TauCeti.Stack.twoFiberProduct.fst.{1,0} c c
  let b : StackInGroupoids.Hom R P := TauCeti.Stack.twoFiberProduct.snd.{1,0} c c
  let θ := dmModuleSquareOfCell c a c b (twoFibreProductComm c c) hZ hP hP hR
  let e := fixedModuleDescentIso p O.transition (groupSchemeActionProjectionPseudofunctor G X)
    act.smul a b O.before O.afterAction hX hP hGX hR A.zero lin.linZero.lin
  have hW : (dmModulePullback a hP hR).map (n.hom ≫ (dmModulePullback p hX hP).map A.differential) ≫ e.hom =
      θ.hom.app N ≫ (dmModulePullback b hP hR).map (n.hom ≫ (dmModulePullback p hX hP).map A.differential) :=
    (DmTorsorModuleMarking_iff c p act O hX hP hZ hGX
      (n.hom ≫ (dmModulePullback p hX hP).map A.differential) lin.linZero.lin).mp hw
  have hM : (dmModulePullback a hP hR).map m.hom ≫ e.hom =
      θ.hom.app M ≫ (dmModulePullback b hP hR).map m.hom :=
    (DmTorsorModuleMarking_iff c p act O hX hP hZ hGX m.hom lin.linZero.lin).mp hz
  -- The kernel-pair equation for a composite with an inverse, cancelling on
  -- the right by the second pullback of the marking's forward map. Proved over
  -- abstract functors so no concrete pullback is unfolded.
  have hgen : ∀ {C D : Type 2} [Category.{1, 2} C] [Category.{1, 2} D] (Fa Fb : C ⥤ D)
      (X Y Z : C) (w : X ⟶ Y) (t : Y ⟶ Z) (s : Z ⟶ Y) [IsIso s]
      (θX : Fa.obj X ⟶ Fb.obj X) (θZ : Fa.obj Z ⟶ Fb.obj Z) (eh : Fa.obj Y ⟶ Fb.obj Y)
      (hts : t ≫ s = 𝟙 Y),
      Fa.map w ≫ eh = θX ≫ Fb.map w → Fa.map s ≫ eh = θZ ≫ Fb.map s →
      Fa.map (w ≫ t) ≫ θZ = θX ≫ Fb.map (w ≫ t) := by
    intro C D _ _ Fa Fb X Y Z w t s _ θX θZ eh hts hWa hMa
    apply (cancel_mono (Fb.map s)).mp
    calc (Fa.map (w ≫ t) ≫ θZ) ≫ Fb.map s
        = Fa.map w ≫ Fa.map t ≫ (θZ ≫ Fb.map s) := by
          simp only [Category.assoc, Functor.map_comp]
      _ = Fa.map w ≫ eh := by
          rw [← hMa, ← Category.assoc (Fa.map t) (Fa.map s) eh, ← Functor.map_comp, hts,
            CategoryTheory.Functor.map_id, Category.id_comp]
      _ = θX ≫ Fb.map w := hWa
      _ = (θX ≫ Fb.map (w ≫ t)) ≫ Fb.map s := by
          rw [Functor.map_comp, Category.assoc θX (Fb.map w ≫ Fb.map t) (Fb.map s),
            Category.assoc (Fb.map w) (Fb.map t) (Fb.map s), ← Functor.map_comp, hts,
            CategoryTheory.Functor.map_id, Category.comp_id]
  have hker : (dmModulePullback a hP hR).map
        ((n.hom ≫ (dmModulePullback p hX hP).map A.differential) ≫ m.inv) ≫ θ.hom.app M =
      θ.hom.app N ≫ (dmModulePullback b hP hR).map
        ((n.hom ≫ (dmModulePullback p hX hP).map A.differential) ≫ m.inv) :=
    hgen (dmModulePullback a hP hR) (dmModulePullback b hP hR)
      ((dmModulePullback c hZ hP).obj N) ((dmModulePullback p hX hP).obj A.zero)
      ((dmModulePullback c hZ hP).obj M)
      (n.hom ≫ (dmModulePullback p hX hP).map A.differential) m.inv m.hom
      (θ.hom.app N) (θ.hom.app M) e.hom (Iso.inv_hom_id m) hW hM
  -- Descend the composite to a differential on Z.
  obtain ⟨d, hd, -⟩ := dmPullback_existsUnique c hP hZ hc l he hu hr
    ((n.hom ≫ (dmModulePullback p hX hP).map A.differential) ≫ m.inv) hker
  have hcomm : n.hom ≫ (dmModulePullback p hX hP).map A.differential =
      (dmModulePullback c hZ hP).map d ≫ m.hom := by
    rw [hd, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  let earr : (dmModulePullback c hZ hP).mapArrow.obj (Arrow.mk d) ≅
      (dmModulePullback p hX hP).mapArrow.obj (Arrow.mk A.differential) :=
    Arrow.isoMk n m hcomm
  have hn' : DmTorsorModuleMarking c p act O hX hP hZ hGX earr.hom.left lin.linNeg.lin := by
    show DmTorsorModuleMarking c p act O hX hP hZ hGX (Arrow.isoMk n m hcomm : (dmModulePullback c hZ hP).mapArrow.obj (Arrow.mk d) ≅ (dmModulePullback p hX hP).mapArrow.obj (Arrow.mk A.differential)).hom.left
      lin.linNeg.lin
    exact hn
  have hz' : DmTorsorModuleMarking c p act O hX hP hZ hGX earr.hom.right lin.linZero.lin := by
    show DmTorsorModuleMarking c p act O hX hP hZ hGX (Arrow.isoMk n m hcomm : (dmModulePullback c hZ hP).mapArrow.obj (Arrow.mk d) ≅ (dmModulePullback p hX hP).mapArrow.obj (Arrow.mk A.differential)).hom.right
      lin.linZero.lin
    exact hz
  obtain ⟨j, -, hm⟩ := torsorMarking_of_arrowSquare c p act O hX hP hZ hGX K A lin desc hs
    (Arrow.mk d) hl hr earr hn' hz'
  exact ⟨d, j ≪≫ (dmStackDerivedPullback p hX hP).mapIso A.iso, hm⟩
end HodgeAtoms
