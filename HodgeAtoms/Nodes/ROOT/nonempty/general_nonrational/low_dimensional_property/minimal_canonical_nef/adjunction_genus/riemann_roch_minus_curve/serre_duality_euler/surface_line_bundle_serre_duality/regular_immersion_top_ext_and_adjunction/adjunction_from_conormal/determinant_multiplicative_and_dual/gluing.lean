module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.determinant_line_bundle.invertible
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.ExteriorPower.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Restriction.Closed
import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Restriction.Pushforward
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Hom
import TauCeti.Algebra.Category.ModuleCat.Sheaf.LocalIsomorphism
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fin.SuccPred
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.determinant_line_bundle.frame_transition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.determinant_line_bundle.frame_transition_public.determinantLineBundleFrameMatrixExistenceUnique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.determinant_line_bundle.cover_frame_independence.atlas_gluing

public section

open CategoryTheory AlgebraicGeometry TopologicalSpace CategoryTheory.MonoidalCategory

namespace HodgeAtoms

/-- On a common restriction of two framed opens, the determinant-frame values at `1`
differ by the determinant of the frame transition matrix. -/
private theorem determinantFrameScalesByDet
    (Y : Scheme) (r : ℕ) (E : Y.Modules) (ι : Type) (U : ι → Y.Opens)
    (e : ∀ i, SheafOfModules.free (R := Y.ringCatSheaf.over (U i))
      (ULift (Fin r)) ≅ E.over (U i)) :
    let (V : Y.Opens) : CommRing (↑(Y.ringCatSheaf.obj.obj (.op V))) :=
      (Y.sheaf.obj.obj (.op V)).commRing
    let E' : PresheafOfModulesOfCommRing Y.presheaf :=
      (Scheme.Modules.toPresheafOfModules Y).obj E
    let frameVector (i : ι) (V : Y.Opens) (f : V ⟶ U i) (k : Fin r) : E'.obj (.op V) :=
      (e i).hom.val.app (.op (Over.mk f))
        ((SheafOfModules.ιFree (R := Y.ringCatSheaf.over (U i)) (ULift.up k)).val.app
          (.op (Over.mk f))
          (1 : (Y.ringCatSheaf.over (U i)).obj.obj (.op (Over.mk f))))
    let frameRelation (i j : ι) (V : Y.Opens) (fi : V ⟶ U i) (fj : V ⟶ U j)
        (G : Matrix (Fin r) (Fin r) (Y.presheaf.obj (.op V))) : Prop :=
      ∀ k, frameVector i V fi k = ∑ l, G l k • frameVector j V fj l
    ∀ i j (W : Y.Opens) (fi : W ⟶ U i) (fj : W ⟶ U j)
      (G : Matrix (Fin r) (Fin r) (Y.presheaf.obj (.op W))),
      frameRelation i j W fi fj G →
        let hEi := (HodgeAtoms.determinant_line_bundle_invertible Y r E).1 (U i) (e i)
        let hEj := (HodgeAtoms.determinant_line_bundle_invertible Y r E).1 (U j) (e j)
        let θi := Classical.choose hEi
        let θj := Classical.choose hEj
        let overi := SheafOfModules.overFunctor Y.ringCatSheaf (U i)
        let overj := SheafOfModules.overFunctor Y.ringCatSheaf (U j)
        let src_i := θi ≪≫
          overi.mapIso (SheafOfModules.exteriorPowerIso (R := Y.sheaf) r E).symm
        let src_j := θj ≪≫
          overj.mapIso (SheafOfModules.exteriorPowerIso (R := Y.sheaf) r E).symm
        let D := (SheafOfModules.exteriorPower Y.sheaf r).obj E
        let Dpres := (Scheme.Modules.toPresheafOfModules Y).obj D
        let li : (Y.presheaf.obj (.op W)) ≃ₗ[Y.presheaf.obj (.op W)]
            (Dpres.obj (.op W)) :=
          ((SheafOfModules.evaluation (Y.ringCatSheaf.over (U i))
            (.op (Over.mk fi))).mapIso src_i).toLinearEquiv
        let lj : (Y.presheaf.obj (.op W)) ≃ₗ[Y.presheaf.obj (.op W)]
            (Dpres.obj (.op W)) :=
          ((SheafOfModules.evaluation (Y.ringCatSheaf.over (U j))
            (.op (Over.mk fj))).mapIso src_j).toLinearEquiv
        li (1 : Y.presheaf.obj (.op W)) = G.det • lj (1 : Y.presheaf.obj (.op W)) := by
  classical
  intro inst E' frameVector frameRelation i j W fi fj G hG hEi hEj θi θj overi overj src_i
    src_j D Dpres li lj
  let Sdet : Y.Modules :=
    (PresheafOfModules.sheafification (R := Y.ringCatSheaf) (𝟙 Y.ringCatSheaf.obj)).obj
      ((Scheme.Modules.toPresheafOfModules Y ⋙
        PresheafOfModulesOfCommRing.exteriorPower (R := Y.presheaf) r).obj E)
  let Spres := (Scheme.Modules.toPresheafOfModules Y).obj Sdet
  let ψ : Spres.obj (.op W) →ₗ[Y.presheaf.obj (.op W)] Dpres.obj (.op W) :=
    ((SheafOfModules.evaluation Y.ringCatSheaf (.op W)).map
      (SheafOfModules.exteriorPowerIso (R := Y.sheaf) r E).inv).hom
  have hli : li (1 : Y.presheaf.obj (.op W)) =
      ψ (θi.hom.val.app (.op (Over.mk fi)) (1 : Y.presheaf.obj (.op W))) := by
    rfl
  have hlj : lj (1 : Y.presheaf.obj (.op W)) =
      ψ (θj.hom.val.app (.op (Over.mk fj)) (1 : Y.presheaf.obj (.op W))) := by
    rfl
  rw [hli, hlj]
  have hθi := (Classical.choose_spec hEi).1 (Over.mk fi)
  have hθj := (Classical.choose_spec hEj).1 (Over.mk fj)
  rw [hθi, hθj]
  let η := (PresheafOfModules.sheafificationAdjunction
      (R := Y.ringCatSheaf) (𝟙 Y.ringCatSheaf.obj)).unit.app
    ((Scheme.Modules.toPresheafOfModules Y ⋙
      PresheafOfModulesOfCommRing.exteriorPower (R := Y.presheaf) r).obj E)
  let wedgeOpen (a : ι) (f : W ⟶ U a) : Spres.obj (.op W) :=
    η.app (.op W)
      (exteriorPower.ιMulti (Y.presheaf.obj (.op W)) r (fun k => frameVector a W f k))
  have hscale : wedgeOpen i fi = G.det • wedgeOpen j fj :=
    determinantLineBundleFrameWedgeTransition Y r E ι U e i j W fi fj G hG
  change ψ (wedgeOpen i fi) = G.det • ψ (wedgeOpen j fj)
  rw [hscale]
  exact map_smul ψ G.det (wedgeOpen j fj)

set_option backward.isDefEq.respectTransparency false in
/-- On a slice, the value at `1` of a tensor of two maps out of the unit, followed by the
inverse restriction-tensor comparison, is the global tensor map on the two values at `1`. -/
private theorem overTensorUnitFrameValue
    (Y : Scheme) (M N : SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf Y.sheaf))
    (X : Y.Opens) (V : (Over X)ᵒᵖ)
    (p : SheafOfModules.unit (Y.ringCatSheaf.over X) ⟶ M.over X)
    (q : SheafOfModules.unit (Y.ringCatSheaf.over X) ⟶ N.over X) :
    letI : MonoidalCategory (SheafOfModules (Y.ringCatSheaf.over X)) :=
      TauCeti.SheafOfModules.monoidalCategory (Y.sheaf.over X)
    letI : MonoidalCategory (SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf Y.sheaf)) :=
      TauCeti.SheafOfModules.monoidalCategory Y.sheaf
    ((ρ_ (SheafOfModules.unit (Y.ringCatSheaf.over X))).inv ≫ (p ⊗ₘ q) ≫
        (M.overTensorIso N X).inv).val.app V (1 : (Y.ringCatSheaf.over X).obj.obj V) =
      (Functor.LaxMonoidal.μ
        (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf Y.sheaf))
        M N).app ((Over.forget X).op.obj V)
          (p.val.app V (1 : (Y.ringCatSheaf.over X).obj.obj V) ⊗ₜ[
              Y.sheaf.obj.obj ((Over.forget X).op.obj V)]
            q.val.app V (1 : (Y.ringCatSheaf.over X).obj.obj V)) := by
  let : MonoidalCategory (SheafOfModules (Y.ringCatSheaf.over X)) :=
    TauCeti.SheafOfModules.monoidalCategory (Y.sheaf.over X)
  let : MonoidalCategory (SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf Y.sheaf)) :=
    TauCeti.SheafOfModules.monoidalCategory Y.sheaf
  let u := SheafOfModules.unit (Y.ringCatSheaf.over X)
  let F := SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf (Y.sheaf.over X))
  let one : (Y.ringCatSheaf.over X).obj.obj V := 1
  have key : F.map ((ρ_ u).inv ≫ (p ⊗ₘ q)) =
      (ρ_ (F.obj u)).inv ≫ (F.map p ⊗ₘ F.map q) ≫
        Functor.LaxMonoidal.μ F (M.over X) (N.over X) := by
    rw [F.map_comp, ← Functor.LaxMonoidal.right_unitality_inv, TauCeti.SheafOfModules.forget_ε,
      MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.assoc,
      Functor.LaxMonoidal.μ_natural]
    rfl
  have h1 := congrArg (fun φ => φ.app V one) key
  let pm : M.val.obj ((Over.forget X).op.obj V) := p.val.app V one
  let qn : N.val.obj ((Over.forget X).op.obj V) := q.val.app V one
  have h2 : (F.map ((ρ_ u).inv ≫ (p ⊗ₘ q))).app V one =
      (Functor.LaxMonoidal.μ F (M.over X) (N.over X)).app V
        (pm ⊗ₜ[(Y.sheaf.over X).obj.obj V] qn) := by
    refine h1.trans ?_
    rfl
  calc ((ρ_ u).inv ≫ (p ⊗ₘ q) ≫ (M.overTensorIso N X).inv).val.app V one
      = (M.overTensorIso N X).inv.val.app V
          ((F.map ((ρ_ u).inv ≫ (p ⊗ₘ q))).app V one) := rfl
    _ = (M.overTensorIso N X).inv.val.app V
        ((Functor.LaxMonoidal.μ F (M.over X) (N.over X)).app V
          (pm ⊗ₜ[(Y.sheaf.over X).obj.obj V] qn)) := by rw [h2]
    _ = _ := by
      rw [SheafOfModules.overTensorIso_inv]
      exact SheafOfModules.overFunctor_μ_app_tmul Y.sheaf X M N V pm qn

/-- Precomposing `A⁻¹ ≫ B⁻¹ ≫ C ≫ T⁻¹` by `A` and postcomposing by `T` cancels to `B⁻¹ ≫ C`. -/
private theorem detFrameEquationCancel
    {C : Type*} [Category C] {X X₂ U P Q : C}
    (A : U ≅ X) (B : P ≅ U) (Ciso : P ≅ Q) (T : X₂ ≅ Q) :
    A.hom ≫ (A.symm ≪≫ B.symm ≪≫ Ciso ≪≫ T.symm).hom ≫ T.hom =
      B.inv ≫ Ciso.hom := by
  rw [Iso.trans_hom, Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, Iso.symm_hom, Iso.symm_hom]
  simp only [Category.assoc]
  rw [Iso.hom_inv_id_assoc, Iso.inv_hom_id, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
/-- Once exact-compatible frames are fixed on a cover, the local exterior-product determinant
maps glue to one global isomorphism with the prescribed local frame formula. -/
@[blueprint "multiplicative_iso_gluing"]
theorem determinant_multiplicative_iso_gluing
    (Y : Scheme) (r r' r'' : ℕ) (E' E E'' : Y.Modules)
    (f : E' ⟶ E) (g : E ⟶ E'') (hr : r = r' + r'')
    (I : Type) (U : I → Y.Opens)
    (hU : (Opens.grothendieckTopology Y).CoversTop U)
    (e' : ∀ i, SheafOfModules.free
      (R := Y.ringCatSheaf.over (U i)) (ULift (Fin r')) ≅ E'.over (U i))
    (e : ∀ i, SheafOfModules.free
      (R := Y.ringCatSheaf.over (U i)) (ULift (Fin r)) ≅ E.over (U i))
    (e'' : ∀ i, SheafOfModules.free
      (R := Y.ringCatSheaf.over (U i)) (ULift (Fin r'')) ≅ E''.over (U i))
    (hCompat : ∀ i,
      let fU := (SheafOfModules.overFunctor Y.ringCatSheaf (U i)).map f
      let gU := (SheafOfModules.overFunctor Y.ringCatSheaf (U i)).map g
      (∀ k : Fin r',
        SheafOfModules.ιFree (R := Y.ringCatSheaf.over (U i)) (ULift.up k) ≫
            (e' i).hom ≫ fU =
          SheafOfModules.ιFree (R := Y.ringCatSheaf.over (U i))
              (ULift.up (Fin.cast hr.symm (Fin.castAdd r'' k))) ≫ (e i).hom) ∧
        (∀ k : Fin r',
          SheafOfModules.ιFree (R := Y.ringCatSheaf.over (U i))
              (ULift.up (Fin.cast hr.symm (Fin.castAdd r'' k))) ≫
              (e i).hom ≫ gU = 0) ∧
        (∀ k : Fin r'',
          SheafOfModules.ιFree (R := Y.ringCatSheaf.over (U i))
              (ULift.up (Fin.cast hr.symm (Fin.natAdd r' k))) ≫
              (e i).hom ≫ gU =
            SheafOfModules.ιFree (R := Y.ringCatSheaf.over (U i)) (ULift.up k) ≫
              (e'' i).hom)) :
    let D := (SheafOfModules.exteriorPower Y.sheaf r).obj E
    let D' := (SheafOfModules.exteriorPower Y.sheaf r').obj E'
    let D'' := (SheafOfModules.exteriorPower Y.sheaf r'').obj E''
    ∃ φ : D ≅ D' ⊗ D'',
      ∀ i,
        letI : MonoidalCategory
            (SheafOfModules (Y.ringCatSheaf.over (U i))) :=
          TauCeti.SheafOfModules.monoidalCategory (Y.sheaf.over (U i))
        let hE := (HodgeAtoms.determinant_line_bundle_invertible Y r E).1 (U i) (e i)
        let hE' := (HodgeAtoms.determinant_line_bundle_invertible Y r' E').1 (U i) (e' i)
        let hE'' := (HodgeAtoms.determinant_line_bundle_invertible Y r'' E'').1
          (U i) (e'' i)
        let θE := Classical.choose hE
        let θE' := Classical.choose hE'
        let θE'' := Classical.choose hE''
        let over := SheafOfModules.overFunctor Y.ringCatSheaf (U i)
        let detFrame := θE ≪≫
          over.mapIso (SheafOfModules.exteriorPowerIso (R := Y.sheaf) r E).symm
        let detFrame' := θE' ≪≫
          over.mapIso (SheafOfModules.exteriorPowerIso (R := Y.sheaf) r' E').symm
        let detFrame'' := θE'' ≪≫
          over.mapIso (SheafOfModules.exteriorPowerIso (R := Y.sheaf) r'' E'').symm
        detFrame.hom ≫ over.map φ.hom ≫ (D'.overTensorIso D'' (U i)).hom =
          (ρ_ (SheafOfModules.unit (Y.ringCatSheaf.over (U i)))).inv ≫
            (detFrame'.hom ⊗ₘ detFrame''.hom) := by
  classical
  letI : MonoidalCategory (SheafOfModules Y.ringCatSheaf) :=
    TauCeti.SheafOfModules.monoidalCategory (R := Y.sheaf)
  let D := (SheafOfModules.exteriorPower Y.sheaf r).obj E
  let D' := (SheafOfModules.exteriorPower Y.sheaf r').obj E'
  let D'' := (SheafOfModules.exteriorPower Y.sheaf r'').obj E''
  let Nbundle := D' ⊗ D''
  let Npres := (Scheme.Modules.toPresheafOfModules Y).obj Nbundle
  let localIso : ∀ i, D.over (U i) ≅ Nbundle.over (U i) := fun i =>
    letI : MonoidalCategory (SheafOfModules (Y.ringCatSheaf.over (U i))) :=
      TauCeti.SheafOfModules.monoidalCategory (Y.sheaf.over (U i))
    let hE := (HodgeAtoms.determinant_line_bundle_invertible Y r E).1 (U i) (e i)
    let hE' := (HodgeAtoms.determinant_line_bundle_invertible Y r' E').1 (U i) (e' i)
    let hE'' := (HodgeAtoms.determinant_line_bundle_invertible Y r'' E'').1 (U i) (e'' i)
    let θE := Classical.choose hE
    let θE' := Classical.choose hE'
    let θE'' := Classical.choose hE''
    let over := SheafOfModules.overFunctor Y.ringCatSheaf (U i)
    let detFrame := θE ≪≫
      over.mapIso (SheafOfModules.exteriorPowerIso (R := Y.sheaf) r E).symm
    let detFrame' := θE' ≪≫
      over.mapIso (SheafOfModules.exteriorPowerIso (R := Y.sheaf) r' E').symm
    let detFrame'' := θE'' ≪≫
      over.mapIso (SheafOfModules.exteriorPowerIso (R := Y.sheaf) r'' E'').symm
    detFrame.symm ≪≫ (ρ_ (SheafOfModules.unit (Y.ringCatSheaf.over (U i)))).symm ≪≫
      (detFrame' ⊗ᵢ detFrame'') ≪≫ (D'.overTensorIso D'' (U i)).symm
  have hcompat : (show Presheaf.FamilyOfElementsOnObjects (D.val.linearHom (D' ⊗ D'')).obj U from
      fun i => (D.linearHomObjEquiv (D' ⊗ D'') (U i)).symm (localIso i).hom).IsCompatible := by
    intro Z i j fi fj
    apply (D.linearHomObjEquiv (D' ⊗ D'') Z).injective
    ext W x
    obtain ⟨W⟩ := W
    change ((D.linearHomObjEquiv (D' ⊗ D'') Z
      ((D.val.linearHom (D' ⊗ D'')).obj.map fi.op
        ((D.linearHomObjEquiv (D' ⊗ D'') (U i)).symm (localIso i).hom))).val.app
        (.op (Over.mk W.hom))) x =
      ((D.linearHomObjEquiv (D' ⊗ D'') Z
      ((D.val.linearHom (D' ⊗ D'')).obj.map fj.op
        ((D.linearHomObjEquiv (D' ⊗ D'') (U j)).symm (localIso j).hom))).val.app
        (.op (Over.mk W.hom))) x
    erw [SheafOfModules.linearHomObjEquiv_map_app,
      SheafOfModules.linearHomObjEquiv_map_app, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply]
    let fi' := W.hom ≫ fi
    let fj' := W.hom ≫ fj
    let hEi := (HodgeAtoms.determinant_line_bundle_invertible Y r E).1 (U i) (e i)
    let hEj := (HodgeAtoms.determinant_line_bundle_invertible Y r E).1 (U j) (e j)
    let hE'i := (HodgeAtoms.determinant_line_bundle_invertible Y r' E').1 (U i) (e' i)
    let hE'j := (HodgeAtoms.determinant_line_bundle_invertible Y r' E').1 (U j) (e' j)
    let hE''i := (HodgeAtoms.determinant_line_bundle_invertible Y r'' E'').1 (U i) (e'' i)
    let hE''j := (HodgeAtoms.determinant_line_bundle_invertible Y r'' E'').1 (U j) (e'' j)
    let θi := Classical.choose hEi
    let θj := Classical.choose hEj
    let θ'i := Classical.choose hE'i
    let θ'j := Classical.choose hE'j
    let θ''i := Classical.choose hE''i
    let θ''j := Classical.choose hE''j
    let overi := SheafOfModules.overFunctor Y.ringCatSheaf (U i)
    let overj := SheafOfModules.overFunctor Y.ringCatSheaf (U j)
    let src_i := θi ≪≫ overi.mapIso (SheafOfModules.exteriorPowerIso (R := Y.sheaf) r E).symm
    let src_j := θj ≪≫ overj.mapIso (SheafOfModules.exteriorPowerIso (R := Y.sheaf) r E).symm
    let det'i := θ'i ≪≫ overi.mapIso (SheafOfModules.exteriorPowerIso (R := Y.sheaf) r' E').symm
    let det'j := θ'j ≪≫ overj.mapIso (SheafOfModules.exteriorPowerIso (R := Y.sheaf) r' E').symm
    let det''i := θ''i ≪≫
      overi.mapIso (SheafOfModules.exteriorPowerIso (R := Y.sheaf) r'' E'').symm
    let det''j := θ''j ≪≫
      overj.mapIso (SheafOfModules.exteriorPowerIso (R := Y.sheaf) r'' E'').symm
    let tgt_i :=
      letI : MonoidalCategory (SheafOfModules (Y.ringCatSheaf.over (U i))) :=
        TauCeti.SheafOfModules.monoidalCategory (Y.sheaf.over (U i))
      (ρ_ (SheafOfModules.unit (Y.ringCatSheaf.over (U i)))).symm ≪≫
        (det'i ⊗ᵢ det''i) ≪≫ (D'.overTensorIso D'' (U i)).symm
    let tgt_j :=
      letI : MonoidalCategory (SheafOfModules (Y.ringCatSheaf.over (U j))) :=
        TauCeti.SheafOfModules.monoidalCategory (Y.sheaf.over (U j))
      (ρ_ (SheafOfModules.unit (Y.ringCatSheaf.over (U j)))).symm ≪≫
        (det'j ⊗ᵢ det''j) ≪≫ (D'.overTensorIso D'' (U j)).symm
    have hloc_i : localIso i = src_i.symm ≪≫ tgt_i := rfl
    have hloc_j : localIso j = src_j.symm ≪≫ tgt_j := rfl
    rw [hloc_i, hloc_j]
    change tgt_i.hom.val.app (.op (Over.mk fi'))
        (src_i.inv.val.app (.op (Over.mk fi')) x) =
      tgt_j.hom.val.app (.op (Over.mk fj'))
        (src_j.inv.val.app (.op (Over.mk fj')) x)
    let Dpres := (Scheme.Modules.toPresheafOfModules Y).obj D
    let li : (Y.presheaf.obj (.op W.left)) ≃ₗ[Y.presheaf.obj (.op W.left)]
        (Dpres.obj (.op W.left)) :=
      ((SheafOfModules.evaluation (Y.ringCatSheaf.over (U i))
        (.op (Over.mk fi'))).mapIso src_i).toLinearEquiv
    let lj : (Y.presheaf.obj (.op W.left)) ≃ₗ[Y.presheaf.obj (.op W.left)]
        (Dpres.obj (.op W.left)) :=
      ((SheafOfModules.evaluation (Y.ringCatSheaf.over (U j))
        (.op (Over.mk fj'))).mapIso src_j).toLinearEquiv
    let ti : (Y.presheaf.obj (.op W.left)) ≃ₗ[Y.presheaf.obj (.op W.left)]
        (Npres.obj (.op W.left)) :=
      ((SheafOfModules.evaluation (Y.ringCatSheaf.over (U i))
        (.op (Over.mk fi'))).mapIso tgt_i).toLinearEquiv
    let tj : (Y.presheaf.obj (.op W.left)) ≃ₗ[Y.presheaf.obj (.op W.left)]
        (Npres.obj (.op W.left)) :=
      ((SheafOfModules.evaluation (Y.ringCatSheaf.over (U j))
        (.op (Over.mk fj'))).mapIso tgt_j).toLinearEquiv
    change ti (li.symm x) = tj (lj.symm x)
    let (V : Y.Opens) : CommRing (↑(Y.ringCatSheaf.obj.obj (.op V))) :=
      (Y.sheaf.obj.obj (.op V)).commRing
    obtain ⟨G, hG, huniq⟩ := determinantLineBundleFrameMatrixExistenceUnique
      Y r E I U e i j W.left fi' fj'
    have hGdet : IsUnit G.det := (Matrix.isUnit_iff_isUnit_det _).mp hG.2
    have hl : li (1 : Y.presheaf.obj (.op W.left)) =
        G.det • lj (1 : Y.presheaf.obj (.op W.left)) :=
      determinantFrameScalesByDet Y r E I U e i j W.left fi' fj' G hG.1
    have ht : ti (1 : Y.presheaf.obj (.op W.left)) =
        G.det • tj (1 : Y.presheaf.obj (.op W.left)) := by
      obtain ⟨G', hG', huniq'⟩ := determinantLineBundleFrameMatrixExistenceUnique
        Y r' E' I U e' i j W.left fi' fj'
      obtain ⟨G'', hG'', huniq''⟩ := determinantLineBundleFrameMatrixExistenceUnique
        Y r'' E'' I U e'' i j W.left fi' fj'
      let eidx : Fin r ≃ Fin r' ⊕ Fin r'' :=
        (finCongr hr).trans finSumFinEquiv.symm
      let embL (k : Fin r') : Fin r := Fin.cast hr.symm (Fin.castAdd r'' k)
      let embR (t : Fin r'') : Fin r := Fin.cast hr.symm (Fin.natAdd r' t)
      have he_inl (k : Fin r') : eidx.symm (Sum.inl k) = embL k := by
        simp [eidx, embL, finSumFinEquiv_apply_left]
      have he_inr (t : Fin r'') : eidx.symm (Sum.inr t) = embR t := by
        simp [eidx, embR, finSumFinEquiv_apply_right]
      have h_f_on (a : I) (fa : W.left ⟶ U a) (k : Fin r') :
          (f.val.app (.op W.left))
              ((e' a).hom.val.app (.op (Over.mk fa))
                ((SheafOfModules.ιFree (R := Y.ringCatSheaf.over (U a)) (ULift.up k)).val.app
                  (.op (Over.mk fa))
                  (1 : (Y.ringCatSheaf.over (U a)).obj.obj (.op (Over.mk fa))))) =
            (e a).hom.val.app (.op (Over.mk fa))
              ((SheafOfModules.ιFree (R := Y.ringCatSheaf.over (U a))
                  (ULift.up (embL k))).val.app
                (.op (Over.mk fa))
                (1 : (Y.ringCatSheaf.over (U a)).obj.obj (.op (Over.mk fa)))) := by
        let fU := (SheafOfModules.overFunctor Y.ringCatSheaf (U a)).map f
        have eq_mor :
            SheafOfModules.ιFree (R := Y.ringCatSheaf.over (U a)) (ULift.up k) ≫
                (e' a).hom ≫ fU =
              SheafOfModules.ιFree (R := Y.ringCatSheaf.over (U a))
                  (ULift.up (embL k)) ≫ (e a).hom := by
          simpa [fU, embL] using (hCompat a).1 k
        exact congrArg
          (fun φ : SheafOfModules.unit (Y.ringCatSheaf.over (U a)) ⟶ E.over (U a) =>
            φ.val.app (.op (Over.mk fa))
              (1 : (Y.ringCatSheaf.over (U a)).obj.obj (.op (Over.mk fa)))) eq_mor
      have h_g_zero (a : I) (fa : W.left ⟶ U a) (k : Fin r') :
          (g.val.app (.op W.left))
              ((e a).hom.val.app (.op (Over.mk fa))
                ((SheafOfModules.ιFree (R := Y.ringCatSheaf.over (U a))
                    (ULift.up (embL k))).val.app
                  (.op (Over.mk fa))
                  (1 : (Y.ringCatSheaf.over (U a)).obj.obj (.op (Over.mk fa))))) = 0 := by
        let gU := (SheafOfModules.overFunctor Y.ringCatSheaf (U a)).map g
        have eq_mor :
            SheafOfModules.ιFree (R := Y.ringCatSheaf.over (U a))
                (ULift.up (embL k)) ≫ (e a).hom ≫ gU = 0 := by
          simpa [gU, embL] using (hCompat a).2.1 k
        exact congrArg
          (fun φ : SheafOfModules.unit (Y.ringCatSheaf.over (U a)) ⟶ E''.over (U a) =>
            φ.val.app (.op (Over.mk fa))
              (1 : (Y.ringCatSheaf.over (U a)).obj.obj (.op (Over.mk fa)))) eq_mor
      have h_g_right (a : I) (fa : W.left ⟶ U a) (t : Fin r'') :
          (g.val.app (.op W.left))
              ((e a).hom.val.app (.op (Over.mk fa))
                ((SheafOfModules.ιFree (R := Y.ringCatSheaf.over (U a))
                    (ULift.up (embR t))).val.app
                  (.op (Over.mk fa))
                  (1 : (Y.ringCatSheaf.over (U a)).obj.obj (.op (Over.mk fa))))) =
            (e'' a).hom.val.app (.op (Over.mk fa))
              ((SheafOfModules.ιFree (R := Y.ringCatSheaf.over (U a)) (ULift.up t)).val.app
                (.op (Over.mk fa))
                (1 : (Y.ringCatSheaf.over (U a)).obj.obj (.op (Over.mk fa)))) := by
        let gU := (SheafOfModules.overFunctor Y.ringCatSheaf (U a)).map g
        have eq_mor :
            SheafOfModules.ιFree (R := Y.ringCatSheaf.over (U a))
                (ULift.up (embR t)) ≫ (e a).hom ≫ gU =
              SheafOfModules.ιFree (R := Y.ringCatSheaf.over (U a)) (ULift.up t) ≫
                (e'' a).hom := by
          simpa [gU, embR] using (hCompat a).2.2 t
        exact congrArg
          (fun φ : SheafOfModules.unit (Y.ringCatSheaf.over (U a)) ⟶ E''.over (U a) =>
            φ.val.app (.op (Over.mk fa))
              (1 : (Y.ringCatSheaf.over (U a)).obj.obj (.op (Over.mk fa)))) eq_mor
      let UR : Matrix (Fin r') (Fin r'') (Y.presheaf.obj (.op W.left)) :=
        fun l t => G (embL l) (embR t)
      let LR : Matrix (Fin r'') (Fin r'') (Y.presheaf.obj (.op W.left)) :=
        fun s t => G (embR s) (embR t)
      let B : Matrix (Fin r' ⊕ Fin r'') (Fin r' ⊕ Fin r'') (Y.presheaf.obj (.op W.left)) :=
        Matrix.fromBlocks G' UR (0 : Matrix (Fin r'') (Fin r') (Y.presheaf.obj (.op W.left))) LR
      let Gnew : Matrix (Fin r) (Fin r) (Y.presheaf.obj (.op W.left)) :=
        B.reindex eidx.symm eidx.symm
      have hGnew_apply (row col : Fin r) : Gnew row col = B (eidx row) (eidx col) := by
        simp [Gnew, Matrix.reindex_apply]
      have hblock : G.det = G'.det * G''.det := by
        let frame (a : I) (fa : W.left ⟶ U a) (q : Fin r) :=
          (e a).hom.val.app (.op (Over.mk fa))
            ((SheafOfModules.ιFree (R := Y.ringCatSheaf.over (U a)) (ULift.up q)).val.app
              (.op (Over.mk fa))
              (1 : (Y.ringCatSheaf.over (U a)).obj.obj (.op (Over.mk fa))))
        let frame' (a : I) (fa : W.left ⟶ U a) (q : Fin r') :=
          (e' a).hom.val.app (.op (Over.mk fa))
            ((SheafOfModules.ιFree (R := Y.ringCatSheaf.over (U a)) (ULift.up q)).val.app
              (.op (Over.mk fa))
              (1 : (Y.ringCatSheaf.over (U a)).obj.obj (.op (Over.mk fa))))
        let frame'' (a : I) (fa : W.left ⟶ U a) (q : Fin r'') :=
          (e'' a).hom.val.app (.op (Over.mk fa))
            ((SheafOfModules.ιFree (R := Y.ringCatSheaf.over (U a)) (ULift.up q)).val.app
              (.op (Over.mk fa))
              (1 : (Y.ringCatSheaf.over (U a)).obj.obj (.op (Over.mk fa))))
        let fLin := (f.val.app (.op W.left)).hom
        have hf (v) : (f.val.app (.op W.left)) v = fLin v := rfl
        let gLin := (g.val.app (.op W.left)).hom
        have hg (v) : (g.val.app (.op W.left)) v = gLin v := rfl
        have hcoeff_ul (l k : Fin r') : Gnew (embL l) (embL k) = G' l k := by
          have hrow : eidx (embL l) = Sum.inl l := by
            simpa [he_inl] using eidx.apply_symm_apply (Sum.inl l)
          have hcol : eidx (embL k) = Sum.inl k := by
            simpa [he_inl] using eidx.apply_symm_apply (Sum.inl k)
          simp [hGnew_apply, hrow, hcol, B, Matrix.fromBlocks_apply₁₁]
        have hcoeff_ll (t : Fin r'') (k : Fin r') : Gnew (embR t) (embL k) = 0 := by
          have hrow : eidx (embR t) = Sum.inr t := by
            simpa [he_inr] using eidx.apply_symm_apply (Sum.inr t)
          have hcol : eidx (embL k) = Sum.inl k := by
            simpa [he_inl] using eidx.apply_symm_apply (Sum.inl k)
          simp [hGnew_apply, hrow, hcol, B, Matrix.fromBlocks_apply₂₁]
        have hcoeff_right (t : Fin r'') (row : Fin r) :
            Gnew row (embR t) = G row (embR t) := by
          have hcol : eidx (embR t) = Sum.inr t := by
            simpa [he_inr] using eidx.apply_symm_apply (Sum.inr t)
          rw [hGnew_apply, hcol]
          cases hrw : eidx row with
          | inl l =>
              have hrow : row = embL l := by
                simpa [hrw, he_inl] using (eidx.symm_apply_apply row).symm
              simp only [hrow, B, UR, Matrix.fromBlocks_apply₁₂]
          | inr s =>
              have hrow : row = embR s := by
                simpa [hrw, he_inr] using (eidx.symm_apply_apply row).symm
              simp only [hrow, B, LR, Matrix.fromBlocks_apply₂₂]
        have hGnew_eq : Gnew = G := by
          refine huniq Gnew ?_
          intro k
          cases hk : eidx k with
          | inr t =>
              have hk' : k = embR t := by
                simpa [hk, he_inr] using (eidx.symm_apply_apply k).symm
              rw [hk', hG.1 (embR t)]
              refine Finset.sum_congr rfl fun row _ => ?_
              rw [hcoeff_right]
          | inl l =>
              have hk' : k = embL l := by
                simpa [hk, he_inl] using (eidx.symm_apply_apply k).symm
              rw [hk', ← Equiv.sum_comp eidx.symm, Fintype.sum_sum_type]
              simp only [he_inl, he_inr, hcoeff_ll, hcoeff_ul, zero_smul,
                Finset.sum_const_zero, add_zero]
              rw [← h_f_on i fi' l]
              erw [hf]
              have hrel := hG'.1 l
              change frame' i fi' l = ∑ x, G' x l • frame' j fj' x at hrel
              unfold frame' at hrel
              erw [hrel, map_sum]
              refine Finset.sum_congr rfl fun l' _ => ?_
              erw [map_smul, ← hf, h_f_on j fj' l']
        have hLR : LR = G'' := by
          refine huniq'' LR ?_
          intro k
          change frame'' i fi' k = ∑ s, LR s k • frame'' j fj' s
          unfold frame''
          rw [← h_g_right i fi' k]
          have hrel := hG.1 (embR k)
          change frame i fi' (embR k) = ∑ row, G row (embR k) • frame j fj' row at hrel
          unfold frame at hrel
          rw [hrel, hg, map_sum]
          simp_rw [map_smul, ← hg]
          rw [← Equiv.sum_comp eidx.symm, Fintype.sum_sum_type]
          simp only [he_inl, he_inr, h_g_zero, h_g_right, LR, smul_zero,
            Finset.sum_const_zero, zero_add]
        have hB : B = Matrix.fromBlocks G' UR
            (0 : Matrix (Fin r'') (Fin r') (Y.presheaf.obj (.op W.left))) G'' := by
          simp [B, hLR]
        have hre : G.reindex eidx eidx = Matrix.fromBlocks G' UR
            (0 : Matrix (Fin r'') (Fin r') (Y.presheaf.obj (.op W.left))) G'' := by
          rw [← hGnew_eq]
          unfold Gnew
          rw [← Equiv.trans_apply, Matrix.reindex_trans, Equiv.symm_trans_self,
            Matrix.reindex_refl_refl, hB]
        calc
          G.det = (G.reindex eidx eidx).det := (Matrix.det_reindex_self eidx G).symm
          _ = G'.det * G''.det := by
            rw [hre, Matrix.det_fromBlocks_zero₂₁]
      rw [hblock]
      let Rng := Y.presheaf.obj (.op W.left)
      let Vi := Opposite.op (Over.mk fi')
      let Vj := Opposite.op (Over.mk fj')
      let evali := SheafOfModules.evaluation (Y.ringCatSheaf.over (U i)) Vi
      let evalj := SheafOfModules.evaluation (Y.ringCatSheaf.over (U j)) Vj
      let li' := (evali.mapIso det'i).toLinearEquiv
      let lj' := (evalj.mapIso det'j).toLinearEquiv
      let li'' := (evali.mapIso det''i).toLinearEquiv
      let lj'' := (evalj.mapIso det''j).toLinearEquiv
      have hs' : li' (1 : Rng) = G'.det • lj' (1 : Rng) :=
        determinantFrameScalesByDet Y r' E' I U e' i j W.left fi' fj' G' hG'.1
      have hs'' : li'' (1 : Rng) = G''.det • lj'' (1 : Rng) :=
        determinantFrameScalesByDet Y r'' E'' I U e'' i j W.left fi' fj' G'' hG''.1
      let D'pres := (Scheme.Modules.toPresheafOfModules Y).obj D'
      let D''pres := (Scheme.Modules.toPresheafOfModules Y).obj D''
      let μglob := (Functor.LaxMonoidal.μ
        (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf Y.sheaf)) D' D'').app
          (.op W.left)
      have hfinal : ∀ (a b : Rng) (x x0 : D'pres.obj (.op W.left))
          (y y0 : D''pres.obj (.op W.left)), x = a • x0 → y = b • y0 →
          μglob (x ⊗ₜ[Rng] y) = (a * b) • μglob (x0 ⊗ₜ[Rng] y0) := by
        rintro a b x x0 y y0 rfl rfl
        rw [TensorProduct.smul_tmul_smul, map_smul]
      have hti := overTensorUnitFrameValue Y D' D'' (U i) Vi det'i.hom det''i.hom
      have htj := overTensorUnitFrameValue Y D' D'' (U j) Vj det'j.hom det''j.hom
      exact hti.trans ((hfinal G'.det G''.det _ _ _ _ hs' hs'').trans
        (congrArg (fun z : Npres.obj (.op W.left) => (G'.det * G''.det) • z) htj.symm))
    have hgen : ti (li.symm (lj (1 : Y.presheaf.obj (.op W.left)))) =
        tj (1 : Y.presheaf.obj (.op W.left)) := by
      apply hGdet.smul_left_cancel.mp
      calc
        G.det • ti (li.symm (lj (1 : Y.presheaf.obj (.op W.left)))) =
            ti (li.symm (G.det • lj (1 : Y.presheaf.obj (.op W.left)))) := by
          rw [map_smul, map_smul]
        _ = ti (1 : Y.presheaf.obj (.op W.left)) := by rw [← hl, li.symm_apply_apply]
        _ = G.det • tj (1 : Y.presheaf.obj (.op W.left)) := ht
    have hx : x = lj.symm x • lj (1 : Y.presheaf.obj (.op W.left)) := by
      rw [← lj.map_smul, smul_eq_mul, mul_one]
      exact (lj.apply_symm_apply x).symm
    rw [hx, map_smul, map_smul, map_smul, map_smul, hgen, lj.symm_apply_apply]
  obtain ⟨Φ, hΦ, -⟩ := determinantAtlasGluingOfCompatible
    (TauCeti.SheafOfModules.ringCatSheaf Y.sheaf) D (D' ⊗ D'') I U hU localIso hcompat
  refine ⟨Φ, ?_⟩
  intro i
  letI : MonoidalCategory (SheafOfModules (Y.ringCatSheaf.over (U i))) :=
    TauCeti.SheafOfModules.monoidalCategory (Y.sheaf.over (U i))
  let hE := (HodgeAtoms.determinant_line_bundle_invertible Y r E).1 (U i) (e i)
  let hE' := (HodgeAtoms.determinant_line_bundle_invertible Y r' E').1 (U i) (e' i)
  let hE'' := (HodgeAtoms.determinant_line_bundle_invertible Y r'' E'').1 (U i) (e'' i)
  let θE := Classical.choose hE
  let θE' := Classical.choose hE'
  let θE'' := Classical.choose hE''
  let over := SheafOfModules.overFunctor Y.ringCatSheaf (U i)
  let detFrame := θE ≪≫
    over.mapIso (SheafOfModules.exteriorPowerIso (R := Y.sheaf) r E).symm
  let detFrame' := θE' ≪≫
    over.mapIso (SheafOfModules.exteriorPowerIso (R := Y.sheaf) r' E').symm
  let detFrame'' := θE'' ≪≫
    over.mapIso (SheafOfModules.exteriorPowerIso (R := Y.sheaf) r'' E'').symm
  let unitIso := ρ_ (SheafOfModules.unit (Y.ringCatSheaf.over (U i)))
  let ot := D'.overTensorIso D'' (U i)
  have hmap : over.map Φ.hom = (localIso i).hom := hΦ i
  have hloc : localIso i =
      detFrame.symm ≪≫ unitIso.symm ≪≫ (detFrame' ⊗ᵢ detFrame'') ≪≫ ot.symm := rfl
  change detFrame.hom ≫ over.map Φ.hom ≫ ot.hom =
    unitIso.inv ≫ (detFrame'.hom ⊗ₘ detFrame''.hom)
  rw [hmap, hloc]
  exact detFrameEquationCancel detFrame unitIso (detFrame' ⊗ᵢ detFrame'') ot

end HodgeAtoms
