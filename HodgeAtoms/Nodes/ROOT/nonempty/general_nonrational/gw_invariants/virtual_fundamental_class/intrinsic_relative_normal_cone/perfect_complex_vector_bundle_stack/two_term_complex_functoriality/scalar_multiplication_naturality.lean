module


public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import Mathlib.CategoryTheory.Sites.Over

@[expose] public section

universe w v u
open CategoryTheory Opposite
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.two_term_complex_functoriality.scalar_multiplication_naturality"]
theorem SheafOfModules.sliceSMul_naturality {O : Sheaf J RingCat.{w}}
    (M : SheafOfModules.{w} O) (U : C) (s : O.obj.obj (op U)) :
    let L := ((SheafOfModules.toSheaf O).obj M).over U
    ∀ {W W' : (Over U)ᵒᵖ} (f : W ⟶ W'),
      AddCommGrpCat.ofHom (DistribSMul.toAddMonoidHom
          (M.val.obj (op W.unop.left)) (O.obj.map W.unop.hom.op s)) ≫ L.obj.map f =
        L.obj.map f ≫ AddCommGrpCat.ofHom (DistribSMul.toAddMonoidHom
          (M.val.obj (op W'.unop.left)) (O.obj.map W'.unop.hom.op s)) := by
  intro L W W' f
  ext m
  change M.val.map f.unop.left.op ((O.obj.map W.unop.hom.op s) • m) =
    (O.obj.map W'.unop.hom.op s) • M.val.map f.unop.left.op m
  have hs : O.obj.map f.unop.left.op (O.obj.map W.unop.hom.op s) =
      O.obj.map W'.unop.hom.op s := by
    change (O.obj.map W.unop.hom.op ≫ O.obj.map f.unop.left.op) s = _
    rw [← O.obj.map_comp, ← op_comp, Over.w f.unop]
  rw [M.val.map_smul, hs]

end
