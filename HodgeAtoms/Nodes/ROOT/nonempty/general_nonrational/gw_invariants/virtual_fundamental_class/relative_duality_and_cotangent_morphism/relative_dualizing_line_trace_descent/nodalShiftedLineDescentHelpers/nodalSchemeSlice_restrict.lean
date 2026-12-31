module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalShiftedLineDescentHelpers.nodalSchemeSliceData
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.chart_section_pullback.laws
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalShiftedLineDescentHelpers.nodalSchemeSlice_mark
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalShiftedLineDescentHelpers.nodalSchemeSlice_arrow
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalShiftedLineDescentHelpers.nodalSchemeSlice_leg
public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
  TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Sheaf TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u v u₁ v₁
local notation "Oet[" X "]" => structureSheafCommRing
  (StackInGroupoids.toSchPseudofunctor X)
local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
local notation "E[" f "," hS "," hX "]" => inducedEtaleRingedToposMorphism f hS hX
local notation "P(" m ")" => Sheaf.modulePullback _ _ m
local notation "DM[" T "]" => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g


local notation "Site(" X ")" => AlgebraicSpaceEtaleObject (StackInGroupoids.toSchPseudofunctor X)
/-- Any family of slice maps acting on marked sections by the nodal transitions commutes with restriction along morphisms of scheme objects. -/
theorem nodalSchemeSlice_restrict
    {X S : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    (hX : IsDeligneMumford X) (τ : NodalLineTransitions f) {I : Type v}
    (U : I → NodalSchemeChart f)
    (hu : ∀ a, IsRepresentableWith (HoldsViaSome @Etale) (U a).toCurve) :
    let A := fun a => (⟨AlgSpace.ofScheme.obj (U a).curve, (U a).toCurve, hu a⟩ : Site(X))
    ∀ d : ∀ a, NodalSchemeSliceData hX (A a),
    let D := fun z : (Σ T : Scheme.{u}, {g : StackInGroupoids.Hom (schemeStack T) X //
        IsRepresentableWith (HoldsViaSome @Etale) g}) => (⟨AlgSpace.ofScheme.obj z.1, z.2.val, z.2.property⟩ : Site(X))
    let M := fun a : I => (letI := sliceForget_isContinuous hX (A a)
      SheafOfModules.pushforward.{u+1} (F := sliceForgetFunctor hX (A a)) (d a).φ).obj (U a).etaleLine
    ∀ (t : ∀ (a b : I) (z : _) (u : D z ⟶ A a) (v : D z ⟶ A b),
        (M a).val.obj (op (Over.mk u)) ⟶ (M b).val.obj (op (Over.mk v))),
    (∀ (a b : I) (z : (Σ T : Scheme.{u}, {g : StackInGroupoids.Hom (schemeStack T) X //
        IsRepresentableWith (HoldsViaSome @Etale) g}))
      (i : z.1 ⟶ (U a).curve) (j : z.1 ⟶ (U b).curve)
      (l : Cell(schemeStack z.1, X; z.2.val, (schemeStackMap i).vcomp (U a).toCurve))
      (r : Cell(schemeStack z.1, X; z.2.val, (schemeStackMap j).vcomp (U b).toCurve))
      (u : D z ⟶ A a) (v : D z ⟶ A b)
      (p : (sectionPairPresheaf (schemeStackMap i) ((sliceForgetFunctor hX (A a)).obj (Over.mk u))
        DM[(U a).curve] DM[z.1]).obj (op (identityChart (AlgSpace.ofScheme.obj z.1))))
      (q : (sectionPairPresheaf (schemeStackMap j) ((sliceForgetFunctor hX (A b)).obj (Over.mk v))
        DM[(U b).curve] DM[z.1]).obj (op (identityChart (AlgSpace.ofScheme.obj z.1)))),
      Etale i → Etale j → u.φ.hom = yoneda.map i → HEq u.iso l →
      v.φ.hom = yoneda.map j → HEq v.iso r →
      p.1 = sliceMap (identityChart (AlgSpace.ofScheme.obj z.1)) →
      q.1 = sliceMap (identityChart (AlgSpace.ofScheme.obj z.1)) →
      ∀ x : (M a).val.obj (op (Over.mk u)),
      ((τ.trans (U a) (U b) z.1 i j (l.symm ≪≫ r)).hom.val.app (op (identityChart (AlgSpace.ofScheme.obj z.1)))).hom
        (etaleSectionPullbackPub (schemeStackMap i) DM[(U a).curve] DM[z.1] (U a).etaleLine
          ((sliceForgetFunctor hX (A a)).obj (Over.mk u)) _ p x) =
      etaleSectionPullbackPub (schemeStackMap j) DM[(U b).curve] DM[z.1] (U b).etaleLine
        ((sliceForgetFunctor hX (A b)).obj (Over.mk v)) _ q ((t a b z u v).hom x)) →
    (∀ (a b : I) (z w : _) (g : D w ⟶ D z) (u : D z ⟶ A a) (v : D z ⟶ A b)
      (u' : D w ⟶ A a) (v' : D w ⟶ A b) (hi : g ≫ u = u') (hj : g ≫ v = v')
      (x : (M a).val.obj (op (Over.mk u))),
      (t a b w u' v').hom (((M a).val.map (Over.homMk g hi : Over.mk u' ⟶ Over.mk u).op).hom x) =
        ((M b).val.map (Over.homMk g hj : Over.mk v' ⟶ Over.mk v).op).hom ((t a b z u v).hom x)) := by
  intro A d D M t ht a b z w g u v u' v' hi hj x
  obtain ⟨h, m, s, eh, gh, gm, hs⟩ := nodalSchemeSlice_arrow hX z w g
  have mark := nodalSchemeSlice_mark hX U hu d
  obtain ⟨i, l, p, ei, ui, ul, hp, ep⟩ := mark a z u
  obtain ⟨j, r, q, ej, vj, vr, hq, eq⟩ := mark b z v
  have leg := nodalSchemeSlice_leg hX U hu d
  obtain ⟨p', ei', ui', ul', hp', ep', fi⟩ :=
    leg a z w g h m s u u' hi i l p eh gh gm hs ei ui ul hp
  obtain ⟨q', ej', vj', vr', hq', eq', fj⟩ :=
    leg b z w g h m s v v' hj j r q eh gh gm hs ej vj vr hq
  let μ : Cell(schemeStack w.1, schemeStack (U a).curve; schemeStackMap (h ≫ i),
      (schemeStackMap h).vcomp (schemeStackMap i)) := eqToIso (schemeStackMap_comp_eq h i)
  let ν : Cell(schemeStack w.1, schemeStack (U b).curve; schemeStackMap (h ≫ j),
      (schemeStackMap h).vcomp (schemeStackMap j)) := eqToIso (schemeStackMap_comp_eq h j)
  let L := m ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (schemeStackMap h) l ≪≫
    (Pseudofunctor.StrongTrans.associator (schemeStackMap h) (schemeStackMap i) (U a).toCurve).symm ≪≫
    Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) μ.symm (U a).toCurve
  let R := m ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (schemeStackMap h) r ≪≫
    (Pseudofunctor.StrongTrans.associator (schemeStackMap h) (schemeStackMap j) (U b).toCurve).symm ≪≫
    Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) ν.symm (U b).toCurve
  have cell : L.symm ≪≫ R =
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) μ (U a).toCurve ≪≫
        Pseudofunctor.StrongTrans.associator (schemeStackMap h) (schemeStackMap i) (U a).toCurve ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (schemeStackMap h) (l.symm ≪≫ r) ≪≫
        (Pseudofunctor.StrongTrans.associator (schemeStackMap h) (schemeStackMap j) (U b).toCurve).symm ≪≫
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) ν.symm (U b).toCurve := by
    apply Iso.ext
    simp [L, R]
  have hn := τ.naturality (U a) (U b) h i j (l.symm ≪≫ r)
  have h₁ := ht a b z i j l r u v p q ei ej ui ul vj vr hp hq x
  have h₂ := ht a b w (h ≫ i) (h ≫ j) L R u' v' p' q' ei' ej' ui' ul' vj' vr' hp' hq'
    (((M a).val.map (Over.homMk g hi : Over.mk u' ⟶ Over.mk u).op).hom x)
  apply eq'
  refine h₂.symm.trans ?_
  rw [cell, hn]
  have H := etaleSectionPullbackPub_naturality_pub (schemeStackMap h) DM[z.1] DM[w.1]
    (τ.trans (U a) (U b) z.1 i j (l.symm ≪≫ r)).hom _ _ s
    (etaleSectionPullbackPub (schemeStackMap i) DM[(U a).curve] DM[z.1] (U a).etaleLine
      ((sliceForgetFunctor hX (A a)).obj (Over.mk u)) _ p x)
  have f₁ := fi x
  have f₂ := fj ((t a b z u v).hom x)
  let C := etaleModuleTwoIso ν DM[(U b).curve] DM[w.1] ≪≫
    etaleModuleCompIso (schemeStackMap j) (schemeStackMap h) DM[(U b).curve] DM[z.1] DM[w.1]
  let α := (τ.trans (U a) (U b) z.1 i j (l.symm ≪≫ r)).hom
  let β := (P(E[schemeStackMap h,DM[z.1],DM[w.1]])).map α
  let T := op (identityChart (AlgSpace.ofScheme.obj w.1))
  have pull := congrArg (fun y => etaleSectionPullbackPub (schemeStackMap h)
    DM[z.1] DM[w.1] ((P(E[schemeStackMap j,DM[(U b).curve],DM[z.1]])).obj (U b).etaleLine)
    (identityChart (AlgSpace.ofScheme.obj z.1)) _ s y) h₁
  have mid := (congrArg (fun y => (β.val.app T).hom y) f₁).trans
    (H.symm.trans (pull.trans f₂.symm))
  have cancel (y : ((P(E[schemeStackMap (h ≫ j),DM[(U b).curve],DM[w.1]])).obj
      (U b).etaleLine).val.obj T) :
      ((C.inv.app (U b).etaleLine).val.app T).hom
        (((C.hom.app (U b).etaleLine).val.app T).hom y) = y := by
    exact congrArg (fun k => (k.val.app T).hom y) (C.hom_inv_id_app (U b).etaleLine)
  exact (congrArg (fun y => ((C.inv.app (U b).etaleLine).val.app T).hom y) mid).trans (cancel _)

end HodgeAtoms
