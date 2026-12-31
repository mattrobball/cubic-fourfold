module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.flat_slice_module_transport
public import TauCeti.AlgebraicGeometry.VectorBundle.TotalSpace
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.flat_slice_vector_module_base_change_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.flat_slice_vector_module_base_change_point

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe v u w

set_option maxHeartbeats 400000 in
set_option backward.isDefEq.respectTransparency false in
/-- Base change of the realized vector modules is induced on points by the
canonical projection from the base-changed total space. -/
@[blueprint "flat_slice_vector_module_base_change"]
theorem flatSlice_vectorModuleBaseChange
    {S : Scheme.{0}} (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{v, u})
    [∀ T : Over S, IsGroupoid (F.obj ⟨op T⟩)]
    (site : StackBigFlatSite S F) {U U' : AsSmall.{w} F.CoGrothendieck} (g : U' ⟶ U) :
    let T := site.structureSheafAsSmall.{v, u, w}
    let W := ringCatSheaf T
    let Q := (AsSmall.down : AsSmall.{w, v, max 1 u} F.CoGrothendieck ⥤ _) ⋙
      Pseudofunctor.CoGrothendieck.forget F
    let V := (Q.obj U).left
    let V' := (Q.obj U').left
    let f := (Q.map g).left
    let p := Over.post Q ⋙ Over.iteratedSliceForward (Q.obj U)
    let p' := Over.post Q ⋙ Over.iteratedSliceForward (Q.obj U')
    let r := flatSlice_vectorModuleRealizationBundle F site U
    let r' := flatSlice_vectorModuleRealizationBundle F site U'
    let G := FiniteLocallyFreeSheaf.toQuasicoherent V ⋙ r.functor
    let G' := FiniteLocallyFreeSheaf.toQuasicoherent V' ⋙ r'.functor
    let e := r.comparison
    let e' := r'.comparison
    ∃ bc : FiniteLocallyFreeSheaf.pullback f ⋙ G' ≅ G ⋙ SheafOfModules.overMap W g,
      ∀ (E : FiniteLocallyFreeSheaf V) (B : Over U')
        (x : ((G'.obj ((FiniteLocallyFreeSheaf.pullback f).obj E)).val.obj (op B))),
        let E' := (FiniteLocallyFreeSheaf.pullback f).obj E
        let x' := ((bc.hom.app E).val.app (op B)) x
        let B₁ := p'.obj B
        let B₂ := p.obj ((Over.map g).obj B)
        let s₁ := ((e'.hom.app ((FiniteLocallyFreeSheaf.toQuasicoherent V').obj E')).app
          (op B) x).down
        let s₂ := ((e.hom.app ((FiniteLocallyFreeSheaf.toQuasicoherent V).obj E)).app
          (op ((Over.map g).obj B)) x').down
        let a := (totalSpaceHomEquiv E' B₁).symm
          ((Scheme.Modules.pullbackObjUnitIso B₁.hom).inv ≫
            Scheme.Modules.bigSectionsEquiv E'.obj B₁ s₁)
        let b := (totalSpaceHomEquiv E B₂).symm
          ((Scheme.Modules.pullbackObjUnitIso B₂.hom).inv ≫
            Scheme.Modules.bigSectionsEquiv E.obj B₂ s₂)
        b.left = a.left ≫ (totalSpacePullbackFst f E).left := by
  dsimp only
  obtain ⟨bc, hsections⟩ := flatSlice_vectorModuleBaseChangeSections F site g
  refine ⟨bc, ?_⟩
  intro E B x
  let Q := (AsSmall.down : AsSmall.{w, v, max 1 u} F.CoGrothendieck ⥤ _) ⋙
    Pseudofunctor.CoGrothendieck.forget F
  let V := (Q.obj U).left
  let V' := (Q.obj U').left
  let f := (Q.map g).left
  let p := Over.post Q ⋙ Over.iteratedSliceForward (Q.obj U)
  let p' := Over.post Q ⋙ Over.iteratedSliceForward (Q.obj U')
  let E' := (FiniteLocallyFreeSheaf.pullback f).obj E
  let B₁ := p'.obj B
  let B₂ := p.obj ((Over.map g).obj B)
  let r := flatSlice_vectorModuleRealizationBundle F site U
  let r' := flatSlice_vectorModuleRealizationBundle F site U'
  let G := FiniteLocallyFreeSheaf.toQuasicoherent V ⋙ r.functor
  let G' := FiniteLocallyFreeSheaf.toQuasicoherent V' ⋙ r'.functor
  let e := r.comparison
  let e' := r'.comparison
  let x' := ((bc.hom.app E).val.app (op B)) x
  let s₁ := ((e'.hom.app ((FiniteLocallyFreeSheaf.toQuasicoherent V').obj E')).app
    (op B) x).down
  let s₂ := ((e.hom.app ((FiniteLocallyFreeSheaf.toQuasicoherent V).obj E)).app
    (op ((Over.map g).obj B)) x').down
  let t₁ := (Scheme.Modules.pullbackObjUnitIso B₁.hom).inv ≫
    Scheme.Modules.bigSectionsEquiv E'.obj B₁ s₁
  let t₂ := (Scheme.Modules.pullbackObjUnitIso B₂.hom).inv ≫
    Scheme.Modules.bigSectionsEquiv E.obj B₂ s₂
  have hsec : t₂ = t₁ ≫
      eqToHom (congrArg (Scheme.Modules.pullback B₁.hom).obj
        (FiniteLocallyFreeSheaf.pullback_obj_obj f E)) ≫
      (Scheme.Modules.pullbackComp B₁.hom f).hom.app E.obj := by
    simpa only [Q, V, V', f, p, p', E', B₁, B₂, r, r', G, G', e, e', x', t₁, t₂] using
      hsections E B x
  have hpoint := flatSliceVectorModuleBaseChangePoint f E t₁ t₂ hsec
  exact congrArg Over.Hom.left hpoint

end HodgeAtoms.Stack
