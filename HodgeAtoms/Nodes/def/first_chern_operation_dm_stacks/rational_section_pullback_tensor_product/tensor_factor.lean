module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Stack.StackInGroupoids
public import StacksFrontier.AlgebraicGeometry.Duality.KoszulRegularNormalExteriorPushforward
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child3_oplax_is_iso.module_inverse_image_tensor_pairing_rhs_transpose
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.tensor_section.api
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback_public.pullback.section_api.api
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback_public.pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child2_bilinear.api.app_tmul

public section

open CategoryTheory MonoidalCategory TauCeti.AlgebraicGeometry Opposite

namespace HodgeAtoms.Stack

universe u w

/-- A tensor section value is the inverse tensor comparison applied to the bilinear sheaf map. -/
theorem tensorSectionValue_pairing
    {C : Type w} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w})
    (A B : SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf R))
    (V : Cᵒᵖ) (x : A.val.obj V) (y : B.val.obj V) :
    let τ := (TauCeti.SheafOfModules.tensorProductIso R A B) ≪≫ (A.tensorUnderlyingIso B).symm
    tensorSectionValue R A B V x y =
      (τ.inv.val.app V).hom ((CategoryTheory.Sheaf.moduleTensorBilinearSheafMap R A B).hom.app V (x, y)) := by
  intro τ
  rw [tensorSectionValue_eq_sheafification, CategoryTheory.Sheaf.moduleTensorBilinearSheafMap_app_tmul]
  let z := (((PresheafOfModules.sheafificationAdjunction
    (𝟙 (TauCeti.SheafOfModules.ringCatSheaf R).obj)).unit.app
      (A.val ⊗ B.val)).app V (TensorProduct.tmul _ x y))
  have hc := congrArg (fun f => (f.val.app V).hom z) (Iso.inv_hom_id (A.tensorUnderlyingIso B))
  exact congrArg (fun t => ((TauCeti.SheafOfModules.tensorProductIso R A B).inv.val.app V).hom t) hc.symm

/-- Transporting a tensor section value along a ring isomorphism agrees with the bilinear sheaf map of the transported modules followed by the scalar transport comparison. -/
theorem tensorSectionValue_transport
    {C : Type w} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w}) {R' : Sheaf J RingCat.{w}}
    (e : TauCeti.SheafOfModules.ringCatSheaf R ≅ R')
    (A B : SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf R))
    (V : Cᵒᵖ) (x : A.val.obj V) (y : B.val.obj V) :
    let P := TauCeti.SheafOfModules.tensorProduct R A B
    let τ := (TauCeti.SheafOfModules.tensorProductIso R A B) ≪≫ (A.tensorUnderlyingIso B).symm
    let eA := Stacks.SheafOfModules.restrictScalarsCompIsoOfCompEqId
      e.hom e.inv e.hom_inv_id A
    let eB := Stacks.SheafOfModules.restrictScalarsCompIsoOfCompEqId
      e.hom e.inv e.hom_inv_id B
    let eP := Stacks.SheafOfModules.restrictScalarsCompIsoOfCompEqId
      e.hom e.inv e.hom_inv_id P
    let κ := (eA.hom ⊗ₘ eB.hom) ≫ τ.inv ≫ eP.inv
    let A' := (SheafOfModules.restrictScalars e.hom).obj ((SheafOfModules.restrictScalars e.inv).obj A)
    let B' := (SheafOfModules.restrictScalars e.hom).obj ((SheafOfModules.restrictScalars e.inv).obj B)
    tensorSectionValue R A B V x y =
      (κ.val.app V).hom ((CategoryTheory.Sheaf.moduleTensorBilinearSheafMap R A' B').hom.app V (x, y)) := by
  intro P τ eA eB eP κ A' B'
  let b := CategoryTheory.Sheaf.moduleTensorBilinearSheafMap R A B
  let b' := CategoryTheory.Sheaf.moduleTensorBilinearSheafMap R A' B'
  have hn : (((eA.hom ⊗ₘ eB.hom).val.app V).hom (b'.hom.app V (x, y))) =
      b.hom.app V ((eA.hom.val.app V).hom x, (eB.hom.val.app V).hom y) := by
    exact congrArg (fun f => f.hom.app V (x,y))
      (CategoryTheory.Sheaf.bilinearSheafMap_naturality R eA.hom eB.hom)
  have hc := congrArg (fun z => (τ.inv.val.app V).hom z) hn
  exact (tensorSectionValue_pairing R A B V x y).trans hc.symm

/-- Evaluating a precomposed `toSheafHom` at a sheafification unit gives the representative section value at the transported point condition. -/
theorem toSheafHom_precomp_eval
    {Y : StackInGroupoids.{u}} (hY : IsDeligneMumford Y)
    (L : SheafOfModules.{u + 1} (structureSheaf Y.toSchPseudofunctor))
    (r : rationalSectionRepresentative Y L)
    {D : Set (dmFiniteTypeProperStacks.points Y)}
    (i : denseOpenSubterminal Y D ⟶ denseOpenSubterminal Y r.1.1)
    (V : (AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)ᵒᵖ)
    (z : (denseOpenSubterminal Y D).obj V) :
    let adj := sheafificationAdjunction (etaleTopology Y.toSchPseudofunctor) (Type (u + 1))
    let g := (presheafToSheaf (etaleTopology Y.toSchPseudofunctor) (Type (u + 1))).map i ≫ rationalSectionRepresentative.toSheafHom hY L r
    g.hom.app V ((adj.unit.app _).app V z) =
      r.2.1 (op ⟨V.unop, (i.app V z).down.down⟩) := by
  intro adj g
  have hh : adj.homEquiv _ _ g = i ≫ rationalSectionRepresentative.toSubterminalHom hY L r := by
    dsimp only [g]
    rw [Adjunction.homEquiv_naturality_left, rationalSectionRepresentative.toSheafHom.eq_def]
    exact congrArg (fun p => i ≫ p) ((adj.homEquiv _ _).apply_symm_apply _)
  have hh' := congrArg (fun p => p.app V z) hh
  rw [rationalSectionRepresentative.toSubterminalHom.eq_def] at hh'
  exact hh'

/-- The sheaf morphism of a tensor representative factors through the bilinear pairing of the two restricted sheaf morphisms. -/
theorem tensorRepresentative_toSheafHom_pairing
    {Y : StackInGroupoids.{u}} (hY : IsDeligneMumford Y)
    (A B : SheafOfModules.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf
      (structureSheafCommRing Y.toSchPseudofunctor)))
    (r : rationalSectionRepresentative Y
      ((SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison Y).inv).obj A))
    (q : rationalSectionRepresentative Y
      ((SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison Y).inv).obj B))
    (i : denseOpenSubterminal Y (tensorRepresentative hY A B r q).1.1 ⟶
      denseOpenSubterminal Y r.1.1)
    (j : denseOpenSubterminal Y (tensorRepresentative hY A B r q).1.1 ⟶
      denseOpenSubterminal Y q.1.1) :
    let R := structureSheafCommRing Y.toSchPseudofunctor
    let fromY := SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison Y).inv
    let toY := SheafOfModules.restrictScalars.{u + 1} (structureSheafComparison Y).hom
    let P := TauCeti.SheafOfModules.tensorProduct R A B
    let A' := toY.obj (fromY.obj A)
    let B' := toY.obj (fromY.obj B)
    let τ := (TauCeti.SheafOfModules.tensorProductIso R A B) ≪≫ (A.tensorUnderlyingIso B).symm
    let eA := Stacks.SheafOfModules.restrictScalarsCompIsoOfCompEqId
      (structureSheafComparison Y).hom (structureSheafComparison Y).inv (structureSheafComparison Y).hom_inv_id A
    let eB := Stacks.SheafOfModules.restrictScalarsCompIsoOfCompEqId
      (structureSheafComparison Y).hom (structureSheafComparison Y).inv (structureSheafComparison Y).hom_inv_id B
    let eP := Stacks.SheafOfModules.restrictScalarsCompIsoOfCompEqId
      (structureSheafComparison Y).hom (structureSheafComparison Y).inv (structureSheafComparison Y).hom_inv_id P
    let κ := (eA.hom ⊗ₘ eB.hom) ≫ τ.inv ≫ eP.inv
    let underR := SheafOfModules.toSheaf (TauCeti.SheafOfModules.ringCatSheaf R) ⋙
      sheafCompose (etaleTopology Y.toSchPseudofunctor) (CategoryTheory.forget AddCommGrpCat.{u + 1})
    let a := presheafToSheaf (etaleTopology Y.toSchPseudofunctor) (Type (u + 1))
    let g := a.map i ≫ rationalSectionRepresentative.toSheafHom hY (fromY.obj A) r
    let k := a.map j ≫ rationalSectionRepresentative.toSheafHom hY (fromY.obj B) q
    rationalSectionRepresentative.toSheafHom hY (fromY.obj P) (tensorRepresentative hY A B r q) =
      (CartesianMonoidalCategory.lift g k ≫ CategoryTheory.Sheaf.moduleTensorBilinearSheafMap R A' B') ≫
        underR.map κ := by
  intro R fromY toY P A' B' τ eA eB eP κ underR a g k
  let adj := sheafificationAdjunction (etaleTopology Y.toSchPseudofunctor) (Type (u + 1))
  apply (adj.homEquiv _ _).injective
  rw [rationalSectionRepresentative.toSheafHom.eq_def]
  rw [Equiv.apply_symm_apply]
  ext V z
  let t := (adj.unit.app (denseOpenSubterminal Y (tensorRepresentative hY A B r q).1.1)).app V z
  let b := CategoryTheory.Sheaf.moduleTensorBilinearSheafMap R A' B'
  rw [rationalSectionRepresentative.toSubterminalHom.eq_def]
  change (tensorRepresentative hY A B r q).2.1 (op ⟨V.unop, z.down.down⟩) =
    (κ.val.app V).hom (b.hom.app V (g.hom.app V t, k.hom.app V t))
  have hg : g.hom.app V t = r.2.1 (op ⟨V.unop, (i.app V z).down.down⟩) :=
    toSheafHom_precomp_eval hY (fromY.obj A) r i V z
  have hk : k.hom.app V t = q.2.1 (op ⟨V.unop, (j.app V z).down.down⟩) :=
    toSheafHom_precomp_eval hY (fromY.obj B) q j V z
  rw [hg, hk]
  exact (tensorRepresentative_sectionData_val_apply hY A B r q V.unop
    (i.app V z).down.down (j.app V z).down.down z.down.down).trans
      (tensorSectionValue_transport R (structureSheafComparison Y) A B V _ _)

/-- The composite tensor comparison for a lax monoidal functor agrees on tensor section values with the bilinear sheaf map comparison. -/
theorem tensorSectionValue_compare
    {C : Type w} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (S : Sheaf J CommRingCat.{w})
    {D : Type*} [Category* D] [MonoidalCategory D]
    (F : D ⥤ SheafOfModules.{w} (TauCeti.SheafOfModules.ringCatSheaf S)) [F.LaxMonoidal]
    {A B A' B' P : D} (f : A' ⟶ A) (g : B' ⟶ B) (k : A ⊗ B ⟶ P)
    {M N : SheafOfModules.{w} (TauCeti.SheafOfModules.ringCatSheaf S)}
    (a : M ≅ F.obj A') (b : N ≅ F.obj B')
    (V : Cᵒᵖ) (x : (F.obj A').val.obj V) (y : (F.obj B').val.obj V) :
    let τ := (TauCeti.SheafOfModules.tensorProductIso S M N) ≪≫ (M.tensorUnderlyingIso N).symm
    let h := τ.hom ≫ ((a.hom ≫ F.map f) ⊗ₘ (b.hom ≫ F.map g)) ≫
      Functor.LaxMonoidal.μ F A B ≫ F.map k
    let d := Functor.LaxMonoidal.μ F A' B' ≫ F.map ((f ⊗ₘ g) ≫ k)
    (h.val.app V).hom (tensorSectionValue S M N V ((a.inv.val.app V).hom x)
        ((b.inv.val.app V).hom y)) =
      (d.val.app V).hom ((CategoryTheory.Sheaf.moduleTensorBilinearSheafMap S
        (F.obj A') (F.obj B')).hom.app V (x, y)) := by
  intro τ h d
  have hh : τ.inv ≫ h = (a.hom ⊗ₘ b.hom) ≫ d := by
    dsimp only [h, d]
    rw [Iso.inv_hom_id_assoc, ← tensorHom_comp_tensorHom, Category.assoc,
      Functor.LaxMonoidal.μ_natural_assoc, Functor.map_comp]
  let p := CategoryTheory.Sheaf.moduleTensorBilinearSheafMap S M N
  let q := CategoryTheory.Sheaf.moduleTensorBilinearSheafMap S (F.obj A') (F.obj B')
  let u := (a.inv.val.app V).hom x
  let v := (b.inv.val.app V).hom y
  let z := p.hom.app V (u, v)
  have hn : ((a.hom ⊗ₘ b.hom).val.app V).hom z =
      q.hom.app V ((a.hom.val.app V).hom u, (b.hom.val.app V).hom v) :=
    congrArg (fun t => t.hom.app V (u, v))
      (CategoryTheory.Sheaf.bilinearSheafMap_naturality S a.hom b.hom)
  have ha : (a.hom.val.app V).hom u = x :=
    congrArg (fun t => (t.val.app V).hom x) a.inv_hom_id
  have hb : (b.hom.val.app V).hom v = y :=
    congrArg (fun t => (t.val.app V).hom y) b.inv_hom_id
  rw [ha, hb] at hn
  have hp := congrArg (fun t => (h.val.app V).hom t) (tensorSectionValue_pairing S M N V u v)
  have he := congrArg (fun t => (t.val.app V).hom z) hh
  exact hp.trans (he.trans (congrArg (fun t => (d.val.app V).hom t) hn))

end HodgeAtoms.Stack
