module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.two_term_complex_functoriality.scalar_multiplication_naturality

@[expose] public section

universe w v u
open CategoryTheory Opposite
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.two_term_complex_functoriality.scalar_multiplication"]
noncomputable def SheafOfModules.sliceSMul {O : Sheaf J RingCat.{w}}
    (M : SheafOfModules.{w} O) (U : C) (s : O.obj.obj (op U)) :
    ((SheafOfModules.toSheaf O).obj M).over U ⟶ ((SheafOfModules.toSheaf O).obj M).over U :=
  ObjectProperty.homMk
    { app := fun W => AddCommGrpCat.ofHom
        (DistribSMul.toAddMonoidHom (M.val.obj (op W.unop.left)) (O.obj.map W.unop.hom.op s))
      naturality := fun {_X _Y} f => (M.sliceSMul_naturality U s f).symm }

end
