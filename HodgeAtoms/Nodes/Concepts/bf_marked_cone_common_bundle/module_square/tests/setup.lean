module
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.tests.api
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.reindex.api
public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack
set_option quotPrecheck false
local notation "O(" Z ")" => (@StackBigFlatSite.structureSheafAsSmall.{0, 1, 1} _ (MarkedConeSlice.F Z) (fun T => MarkedConeSlice.hF Z (op T)) (MarkedConeSlice.site Z))
local notation "C(" Z ")" => AsSmall.{1} (MarkedConeSlice.F Z).CoGrothendieck
local notation "u(" Z ")" => (sliceExtensionTotalComparison (MarkedConeSlice.F Z) ⋙
  (AsSmall.up : _ ⥤ C(Z)))
local notation "sl(" Z ")" => (StackOver.ofSlice (MarkedConeSlice.F Z)
  (MarkedConeSlice.hF Z) (MarkedConeSlice.hStk Z))

/-- The marked point comparison identifies the two chart test functors on the slice. -/
theorem markedChartTestSetup {k : Type} [Field k] {X B : StackOver (Spec (CommRingCat.of k))}
    (p : StackOver.Hom X B) (Z W : MarkedConeSlice X)
    (U P : Scheme.{0}) (l : (schemeStack U).toSchPseudofunctor ⟶ (sl(Z)).X.toSchPseudofunctor)
      (l' : (schemeStack U).toSchPseudofunctor ⟶ (sl(W)).X.toSchPseudofunctor)
      (e : IsRepresentableWith (HoldsViaSome @Etale) l) (e' : IsRepresentableWith (HoldsViaSome @Etale) l')
      (g : (schemeStack P).toSchPseudofunctor ⟶ B.X.toSchPseudofunctor)
      (s : IsRepresentableWith (HoldsViaSome @Smooth) g) (m : U ⟶ P) [o : AlgebraicGeometry.IsClosedImmersion m]
      (d : ofPresheafHom (yoneda.map m) ≫ g ≅ l ≫ Z.e.hom ≫ p.left)
      (d' : ofPresheafHom (yoneda.map m) ≫ g ≅ l' ≫ W.e.hom ≫ p.left)
      (α : l ≫ Z.e.hom ≅ l' ≫ W.e.hom)
    (R : C(W) ⥤ C(Z))
    (b : u(W) ⋙ R ≅ Pseudofunctor.CoGrothendieck.map (W.e.hom ≫ Z.e.inv) ⋙ u(Z))
    (a : R.op ⋙ O(Z).obj ≅ O(W).obj)
    (hb : ∀ y, ∃ h : O(Z).obj.obj (op ((Pseudofunctor.CoGrothendieck.map (W.e.hom ≫ Z.e.inv) ⋙ u(Z)).obj y)) =
          O(W).obj.obj (op (u(W).obj y)),
        O(Z).obj.map (b.hom.app y).op ≫ a.hom.app (op (u(W).obj y)) = eqToHom h) :
    let c : RelativeConeEmbeddingChart (X := (sl(Z)).X) (S := B.X) (Z.e.hom ≫ p.left) := ⟨U,l,e,P,g,s,m,o,d⟩
    let c' : RelativeConeEmbeddingChart (X := (sl(W)).X) (S := B.X) (W.e.hom ≫ p.left) := ⟨U,l',e',P,g,s,m,o,d'⟩
    let : ∀ T : Over (Spec (CommRingCat.of k)), IsGroupoid (Z.F.obj ⟨op T⟩) := fun T => Z.hF (op T)
    let : ∀ T : Over (Spec (CommRingCat.of k)), IsGroupoid (W.F.obj ⟨op T⟩) := fun T => W.hF (op T)
    let E := normalSheafChartEtaleObject c
    let E' := normalSheafChartEtaleObject c'
    let q : C(Z) := ((schemeChartToBigFlat Z.F) ⋙ AsSmall.up).obj E
    let q' : C(W) := ((schemeChartToBigFlat W.F) ⋙ AsSmall.up).obj E'
    let hq : (AsSmall.down.obj q).base.left = U :=
      (E.toX.app ⟨op U⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 U))) |>.2
    let hq' : (AsSmall.down.obj q').base.left = U :=
      (E'.toX.app ⟨op U⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 U))) |>.2
    let y := etaleElemToCoGroth E'.object
      (Functor.elementsMk E'.object.V.obj (op E'.U)
        (E'.chart.inv.hom.app (op E'.U) (𝟙 E'.U)))
    let j₀ : R.obj q' ≅ q :=
      (b.app y).trans (markedChartPointIso p Z W U P l l' e e' g s m d d' α).val
    Nonempty (normalSheafChartTests W.F q' hq' ≅
      (Over.post (X := q') R ⋙ Over.map j₀.hom) ⋙ normalSheafChartTests Z.F q hq) := by
  intro c c' _ _ E E' q q' hq hq' y j₀
  let τ := markedChartPointIso p Z W U P l l' e e' g s m d d' α
  refine (markedChartTestIso Z W (W.e.hom ≫ Z.e.inv) R b a hb y q hq τ.val τ.property).elim
    fun _ hx => hx.2.elim fun test _ => ⟨test⟩

end HodgeAtoms.Stack
