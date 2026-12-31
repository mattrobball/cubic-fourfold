module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_equivariant_torsor_object_marking
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.cochain.api
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent_public.PresentationSquare
import HodgeAtoms.Nodes.Concepts.equivariant_two_term_linearization.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent_public.PresentationSquare.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.lift.double_square
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.lift.paste
import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.module_pullback
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_fibre_product_is_dm

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms

universe u

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- The comparison from derived to termwise pullback is invertible on the termwise pullback of a
two-term complex of vector bundles. -/
theorem dmPullbackCochainComparison_isIso_map_double {W Y X : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom W Y) (f : StackInGroupoids.Hom Y X)
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) (hW : IsDeligneMumford W) (n : ℤ)
    (d : Arrow (DifferentialStackModules X))
    (hl : SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) d.left)
    (hr : SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) d.right) :
    IsIso (dmPullbackCochainComparison g hY hW (((dmModulePullback f hX hY).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj ((cochainDoubleFunctor _ n).obj d))) := by
  let φ : (cochainDoubleFunctor _ n).obj ((dmModulePullback f hX hY).mapArrow.obj d) ≅
      ((dmModulePullback f hX hY).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        ((cochainDoubleFunctor _ n).obj d) :=
    (cochainDoubleFunctorMapComplexIso (dmModulePullback f hX hY) n).app d
  have h := dmPullbackCochainComparison_naturality g hY hW φ.hom
  have h₁ : IsIso (dmPullbackCochainComparison g hY hW
      ((cochainDoubleFunctor _ n).obj ((dmModulePullback f hX hY).mapArrow.obj d))) :=
    dmPullbackCochainComparison_isIso_double g hY hW n _
      (dmModulePullback_preserves_isFiniteLocallyFree f hX hY _ hl)
      (dmModulePullback_preserves_isFiniteLocallyFree f hX hY _ hr)
  have h₂ : IsIso ((dmStackDerivedPullback g hY hW).map (DerivedCategory.Q.map φ.hom) ≫
      dmPullbackCochainComparison g hY hW (((dmModulePullback f hX hY).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj ((cochainDoubleFunctor _ n).obj d))) := by
    rw [h]
    exact IsIso.comp_isIso' h₁ inferInstance
  exact IsIso.of_isIso_comp_left
    ((dmStackDerivedPullback g hY hW).map (DerivedCategory.Q.map φ.hom)) _

/-- A functor takes a commuting hexagon to a commuting hexagon. -/
theorem map_hexagon {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D) {a b c d b' c' : C}
    {f : a ⟶ b} {g : b ⟶ c} {h : c ⟶ d} {f' : a ⟶ b'} {g' : b' ⟶ c'} {h' : c' ⟶ d}
    (w : f ≫ g ≫ h = f' ≫ g' ≫ h') :
    F.map f ≫ F.map g ≫ F.map h = F.map f' ≫ F.map g' ≫ F.map h' := by
  simp only [← Functor.map_comp, w]

/-- Let two faces `a`, `b` of a square over `c` be compared with two maps `s`, `m` to `X` through a map
`t`. If an isomorphism of differentials is marked on both terms by an isomorphism `l` of the pullbacks
along `s` and `m`, then the isomorphism of derived pullbacks that it induces is marked by every map
`δ` that corresponds to `l`. -/
theorem dmDerivedMarking_of_comparison {R P V Z X : StackInGroupoids.{u}}
    (c : StackInGroupoids.Hom P Z) (p : StackInGroupoids.Hom P X)
    (a b : StackInGroupoids.Hom R P) (s m : StackInGroupoids.Hom V X)
    (t : StackInGroupoids.Hom R V)
    (θ : @Iso _ (Pseudofunctor.StrongTrans.homCategory (F := R.toSchPseudofunctor)
      (G := Z.toSchPseudofunctor)) (a.vcomp c) (b.vcomp c))
    (ε₁ : @Iso _ (Pseudofunctor.StrongTrans.homCategory (F := R.toSchPseudofunctor)
      (G := X.toSchPseudofunctor)) (a.vcomp p) (t.vcomp s))
    (ε₂ : @Iso _ (Pseudofunctor.StrongTrans.homCategory (F := R.toSchPseudofunctor)
      (G := X.toSchPseudofunctor)) (b.vcomp p) (t.vcomp m))
    (hX : IsDeligneMumford X) (hP : IsDeligneMumford P) (hZ : IsDeligneMumford Z)
    (hV : IsDeligneMumford V) (hR : IsDeligneMumford R)
    {d : Arrow (DifferentialStackModules Z)} {D : Arrow (DifferentialStackModules X)}
    (hl : SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) D.left)
    (hr : SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) D.right)
    (e : (dmModulePullback c hZ hP).mapArrow.obj d ≅ (dmModulePullback p hX hP).mapArrow.obj D)
    (l : (dmModulePullback s hX hV).mapArrow.obj D ≅ (dmModulePullback m hX hV).mapArrow.obj D)
    (hn : (dmModulePullback a hP hR).map e.hom.left ≫
        (dmModuleSquareOfCell p a s t ε₁ hX hP hV hR).hom.app D.left ≫
          (dmModulePullback t hV hR).map l.hom.left =
      (dmModuleSquareOfCell c a c b θ hZ hP hP hR).hom.app d.left ≫
        (dmModulePullback b hP hR).map e.hom.left ≫
          (dmModuleSquareOfCell p b m t ε₂ hX hP hV hR).hom.app D.left)
    (hz : (dmModulePullback a hP hR).map e.hom.right ≫
        (dmModuleSquareOfCell p a s t ε₁ hX hP hV hR).hom.app D.right ≫
          (dmModulePullback t hV hR).map l.hom.right =
      (dmModuleSquareOfCell c a c b θ hZ hP hP hR).hom.app d.right ≫
        (dmModulePullback b hP hR).map e.hom.right ≫
          (dmModuleSquareOfCell p b m t ε₂ hX hP hV hR).hom.app D.right)
    {K : DerivedCategory (DifferentialStackModules X)}
    (i : DerivedCategory.Q.obj ((cochainDoubleFunctor _ (-1)).obj D) ≅ K)
    (δ : (dmStackDerivedPullback s hX hV).obj K ⟶ (dmStackDerivedPullback m hX hV).obj K)
    (hδ : (dmStackDerivedPullback s hX hV).map i.hom ≫ δ ≫
        (dmStackDerivedPullback m hX hV).map i.inv ≫
        dmPullbackCochainComparison m hX hV ((cochainDoubleFunctor _ (-1)).obj D) =
      dmPullbackCochainComparison s hX hV ((cochainDoubleFunctor _ (-1)).obj D) ≫
        DerivedCategory.Q.map
          ((cochainDoubleFunctorMapComplexIso (dmModulePullback s hX hV) (-1)).inv.app D ≫
            (cochainDoubleFunctor _ (-1)).map l.hom ≫
            (cochainDoubleFunctorMapComplexIso (dmModulePullback m hX hV) (-1)).hom.app D))
    (j : (dmStackDerivedPullback c hZ hP).obj
        (DerivedCategory.Q.obj ((cochainDoubleFunctor _ (-1)).obj d)) ≅
      (dmStackDerivedPullback p hX hP).obj
        (DerivedCategory.Q.obj ((cochainDoubleFunctor _ (-1)).obj D)))
    (hj : dmPullbackCochainComparison c hZ hP ((cochainDoubleFunctor _ (-1)).obj d) ≫
        DerivedCategory.Q.map
          ((cochainDoubleFunctorMapComplexIso (dmModulePullback c hZ hP) (-1)).inv.app d ≫
            (cochainDoubleFunctor _ (-1)).map e.hom ≫
            (cochainDoubleFunctorMapComplexIso (dmModulePullback p hX hP) (-1)).hom.app D) =
      j.hom ≫ dmPullbackCochainComparison p hX hP ((cochainDoubleFunctor _ (-1)).obj D)) :
    ((dmStackDerivedPullback a hP hR).map (j.hom ≫ (dmStackDerivedPullback p hX hP).map i.hom) ≫
        (dmDerivedPullbackSquareOfTwoCell p a s t ε₁ hX hP hV hR).hom.app K) ≫
        (dmStackDerivedPullback t hV hR).map δ =
      (dmDerivedPullbackSquareOfTwoCell c a c b θ hZ hP hP hR).hom.app _ ≫
        (dmStackDerivedPullback b hP hR).map
          (j.hom ≫ (dmStackDerivedPullback p hX hP).map i.hom) ≫
        (dmDerivedPullbackSquareOfTwoCell p b m t ε₂ hX hP hV hR).hom.app K := by
  have hw := cochainDoubleMap_hexagon (dmModulePullback c hZ hP) (dmModulePullback p hX hP)
    (dmModulePullback a hP hR) (dmModulePullback b hP hR) (dmModulePullback s hX hV)
    (dmModulePullback m hX hV) (dmModulePullback t hV hR)
    (dmModuleSquareOfCell c a c b θ hZ hP hP hR) (dmModuleSquareOfCell p a s t ε₁ hX hP hV hR)
    (dmModuleSquareOfCell p b m t ε₂ hX hP hV hR) (-1) e l hn hz
  have hκ := dmPullbackCochainComparison_isIso_double m hX hV (-1) D hl hr
  have hκ' := dmPullbackCochainComparison_isIso_map_double t m hX hV hR (-1) D hl hr
  have hm : Mono ((dmStackDerivedPullback t hV hR).map
        (dmPullbackCochainComparison m hX hV ((cochainDoubleFunctor _ (-1)).obj D)) ≫
      dmPullbackCochainComparison t hV hR
        (((dmModulePullback m hX hV).mapHomologicalComplex (ComplexShape.up ℤ)).obj
          ((cochainDoubleFunctor _ (-1)).obj D))) :=
    @IsIso.mono_of_iso _ _ _ _ _ (IsIso.comp_isIso' (Functor.map_isIso _ _) hκ')
  exact derivedMarking_of_termwise (dmDerivedPullbackSquareOfTwoCell c a c b θ hZ hP hP hR)
    (dmDerivedPullbackSquareOfTwoCell p a s t ε₁ hX hP hV hR)
    (dmDerivedPullbackSquareOfTwoCell p b m t ε₂ hX hP hV hR) i j δ hj hδ
    (dmPullbackCochainComparison_naturality _ hP hR _)
    (dmPullbackCochainComparison_naturality _ hP hR _)
    (dmPullbackCochainComparison_naturality _ hV hR _)
    (dmPullbackCochainComparison_square _ _ _ _ _ hZ hP hP hR _)
    (dmPullbackCochainComparison_square _ _ _ _ _ hX hP hV hR _)
    (dmPullbackCochainComparison_square _ _ _ _ _ hX hP hV hR _)
    (map_hexagon DerivedCategory.Q hw) hm

/-- The descent isomorphism of an equivariant presentation corresponds, through the comparisons with
termwise pullback, to the isomorphism of the two pullbacks of the differential. -/
theorem dmPresentationComparison_of_presentationSquare {S : Scheme.{u}} {G : Over S} [GrpObj G]
    {X : StackInGroupoids.{u}} {b : StackInGroupoids.Hom X (schemeStack S)}
    {act : DmStackGroupAction (G := G) X b} {hX : IsDeligneMumford X}
    {hV : IsDeligneMumford (groupSchemeActionProduct G ⟨X, b⟩).X}
    {K : DerivedCategory (DifferentialStackModules X)} {A : GlobalTwoTermPresentation X hX K}
    {lin : EquivariantTwoTermLinearization S G hX act K A hV}
    {desc : EquivariantActionGroupoidDescent S G hX act K hV (smallEtaleHasDerivedCategory _)
      lin.hTriple (smallEtaleHasDerivedCategory _)}
    (hs : lin.PresentationSquare S G hX (smallEtaleHasDerivedCategory _) desc)
    {pr : StackInGroupoids.Hom (groupSchemeActionProduct G ⟨X, b⟩).X X}
    (hpr : pr = groupSchemeActionProjectionPseudofunctor G ⟨X, b⟩)
    (δ : (dmStackDerivedPullback pr hX hV).obj K ⟶ (dmStackDerivedPullback act.smul hX hV).obj K)
    (hδ : HEq δ desc.descentIso.hom)
    (l : (dmModulePullback pr hX hV).mapArrow.obj (Arrow.mk A.differential) ≅
      (dmModulePullback act.smul hX hV).mapArrow.obj (Arrow.mk A.differential))
    (hl : HEq l (EquivariantTwoTermLinearization.pullbackArrowIso S G hX lin)) :
    (dmStackDerivedPullback pr hX hV).map A.iso.hom ≫
        δ ≫ (dmStackDerivedPullback act.smul hX hV).map A.iso.inv ≫
        dmPullbackCochainComparison act.smul hX hV
          ((cochainDoubleFunctor _ (-1)).obj (Arrow.mk A.differential)) =
      dmPullbackCochainComparison pr hX hV
          ((cochainDoubleFunctor _ (-1)).obj (Arrow.mk A.differential)) ≫
        DerivedCategory.Q.map
          ((cochainDoubleFunctorMapComplexIso (dmModulePullback pr hX hV) (-1)).inv.app
              (Arrow.mk A.differential) ≫
            (cochainDoubleFunctor _ (-1)).map l.hom ≫
            (cochainDoubleFunctorMapComplexIso (dmModulePullback act.smul hX hV) (-1)).hom.app
              (Arrow.mk A.differential)) := by
  subst hpr
  obtain rfl := eq_of_heq hδ
  obtain rfl := eq_of_heq hl
  refine dmPresentationComparison_of_double _ act.smul hX hV (Arrow.mk A.differential) A.iso _ _ ?_
  exact (EquivariantTwoTermLinearization.PresentationSquare_iff hX lin
    (smallEtaleHasDerivedCategory _) desc).mp hs

variable {S : Scheme.{u}} {G : Over S} [GrpObj G] {X : StackOver S}
    {P Z : StackInGroupoids.{u}} (c : StackInGroupoids.Hom P Z)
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
    (d : Arrow (DifferentialStackModules Z))
    (e : (dmModulePullback c hZ hP).mapArrow.obj d ≅
      (dmModulePullback p hX hP).mapArrow.obj (Arrow.mk A.differential))
    (hn : DmTorsorModuleMarking c p act O hX hP hZ hGX e.hom.left lin.linNeg.lin)
    (hz : DmTorsorModuleMarking c p act O hX hP hZ hGX e.hom.right lin.linZero.lin)

include hs hn hz in
/-- An isomorphism of derived pullbacks which is induced, through the comparisons with termwise
pullback, by an isomorphism of differentials marked in both degrees is itself marked. -/
theorem dmTorsorObjectMarking_of_comparison
    (j : (dmStackDerivedPullback c hZ hP).obj
        (DerivedCategory.Q.obj ((cochainDoubleFunctor _ (-1)).obj d)) ≅
      (dmStackDerivedPullback p hX hP).obj
        (DerivedCategory.Q.obj ((cochainDoubleFunctor _ (-1)).obj (Arrow.mk A.differential))))
    (hj : dmPullbackCochainComparison c hZ hP ((cochainDoubleFunctor _ (-1)).obj d) ≫
        DerivedCategory.Q.map
          ((cochainDoubleFunctorMapComplexIso (dmModulePullback c hZ hP) (-1)).inv.app d ≫
            (cochainDoubleFunctor _ (-1)).map e.hom ≫
            (cochainDoubleFunctorMapComplexIso (dmModulePullback p hX hP) (-1)).hom.app
              (Arrow.mk A.differential)) =
      j.hom ≫ dmPullbackCochainComparison p hX hP
        ((cochainDoubleFunctor _ (-1)).obj (Arrow.mk A.differential))) :
    DmEquivariantTorsorObjectMarking c p act O hX hP hZ hGX lin.hTriple
      (j ≪≫ (dmStackDerivedPullback p hX hP).mapIso A.iso) desc := by
  have hR := dmStackFibreProduct_isDeligneMumford c c hP hZ hP
  let l : (dmModulePullback (groupSchemeActionProjectionPseudofunctor G X) hX hGX).mapArrow.obj
        (Arrow.mk A.differential) ≅
      (dmModulePullback act.smul hX hGX).mapArrow.obj (Arrow.mk A.differential) :=
    EquivariantTwoTermLinearization.pullbackArrowIso S G hX lin
  refine CommSq.mk ?_
  exact dmDerivedMarking_of_comparison (R := twoFibreProductStack c c)
    (V := (groupSchemeActionProduct G X).X) c p
    (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} c c)
    (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} c c)
    (groupSchemeActionProjectionPseudofunctor G X) act.smul O.transition
    (twoFibreProductComm.{u, u + 1} c c) O.before O.afterAction hX hP hZ hGX hR A.neg_locallyFree
    A.zero_locallyFree e l
    ((congrArg (_ ≫ _ ≫ (dmModulePullback O.transition hGX hR).map ·)
      (EquivariantTwoTermLinearization.pullbackArrowIso_hom_left hX lin)).trans (hn.comm hR))
    ((congrArg (_ ≫ _ ≫ (dmModulePullback O.transition hGX hR).map ·)
      (EquivariantTwoTermLinearization.pullbackArrowIso_hom_right hX lin)).trans (hz.comm hR))
    A.iso desc.descentIso.hom
    (dmPresentationComparison_of_presentationSquare hs rfl desc.descentIso.hom HEq.rfl l HEq.rfl) j hj

include hs hn hz in
/-- Two compatible module markings of a differential induce a presented identification of derived
pullbacks which is marked by the specified descent datum and which corresponds, through the
comparisons with termwise pullback, to the given identification of differentials. -/
theorem torsorMarking_of_arrowSquare_comparison
    (hl : SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (structureSheafCommRing Z.toSchPseudofunctor)) d.left)
    (hr : SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (structureSheafCommRing Z.toSchPseudofunctor)) d.right) :
    ∃ j : (dmStackDerivedPullback c hZ hP).obj
          (DerivedCategory.Q.obj ((cochainDoubleFunctor _ (-1)).obj d)) ≅
        (dmStackDerivedPullback p hX hP).obj
          (DerivedCategory.Q.obj ((cochainDoubleFunctor _ (-1)).obj (Arrow.mk A.differential))),
      Sheaf.IsPresentedPullbackIso (inducedEtaleRingedToposMorphism c hZ hP)
        (inducedEtaleRingedToposMorphism p hX hP) ((cochainDoubleFunctor _ (-1)).obj d)
        ((cochainDoubleFunctor _ (-1)).obj (Arrow.mk A.differential)) j ∧
      j.hom ≫ dmPullbackCochainComparison p hX hP
          ((cochainDoubleFunctor _ (-1)).obj (Arrow.mk A.differential)) =
        dmPullbackCochainComparison c hZ hP ((cochainDoubleFunctor _ (-1)).obj d) ≫
          DerivedCategory.Q.map
            ((cochainDoubleFunctorMapComplexIso (dmModulePullback c hZ hP) (-1)).inv.app d ≫
              (cochainDoubleFunctor _ (-1)).map e.hom ≫
              (cochainDoubleFunctorMapComplexIso (dmModulePullback p hX hP) (-1)).hom.app
                (Arrow.mk A.differential)) ∧
      DmEquivariantTorsorObjectMarking c p act O hX hP hZ hGX lin.hTriple
        (j ≪≫ (dmStackDerivedPullback p hX hP).mapIso A.iso) desc := by
  have ha := dmPullbackCochainComparison_isIso_double c hZ hP (-1) d hl hr
  have hb := dmPullbackCochainComparison_isIso_double p hX hP (-1) (Arrow.mk A.differential)
    A.neg_locallyFree A.zero_locallyFree
  let k := (cochainDoubleFunctorMapComplexIso (dmModulePullback c hZ hP) (-1)).symm.app d ≪≫
    (cochainDoubleFunctor _ (-1)).mapIso e ≪≫
    (cochainDoubleFunctorMapComplexIso (dmModulePullback p hX hP) (-1)).app
      (Arrow.mk A.differential)
  let j := @asIso _ _ _ _ _ ha ≪≫ DerivedCategory.Q.mapIso k ≪≫ (@asIso _ _ _ _ _ hb).symm
  have h : dmPullbackCochainComparison c hZ hP ((cochainDoubleFunctor _ (-1)).obj d) ≫
      DerivedCategory.Q.map k.hom = j.hom ≫ dmPullbackCochainComparison p hX hP
        ((cochainDoubleFunctor _ (-1)).obj (Arrow.mk A.differential)) := by
    simp only [j, Iso.trans_hom, Iso.symm_hom, asIso_hom, asIso_inv, Functor.mapIso_hom,
      Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  exact ⟨j, isPresentedPullbackIso_of_dmPullbackCochainComparison c p hZ hP hX _ _ j k h, h.symm,
    dmTorsorObjectMarking_of_comparison c p act O hX hP hZ hGX K A lin desc hs d e hn hz j h⟩

end HodgeAtoms
