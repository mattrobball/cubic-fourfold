module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
import HodgeAtoms.Nodes.«def».stack_layer.nonempty_modification_of_eq
import HodgeAtoms.Nodes.«def».stack_layer.nonempty_modification_trans
import HodgeAtoms.Nodes.«def».stack_layer.nonempty_modification_symm_stack
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_modification_ofAlgSpace

/-!
# Naturality of the selected coarse square

The two routes from the selected coarse space of `W` to the ambient coarse space of `Y`
agree: the selected map `t` followed by the image map `jY`, and the image map `jX`
followed by the ambient coarse morphism `fM`. The proof uses only initiality of the
selected coarse map of `W` and the five invertible modifications. No field, residue-field
tower or universe cast enters.
-/

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The selected coarse square commutes on underlying algebraic spaces. -/
@[blueprint "def.stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.selected_coarse_ambient_square"]
theorem selectedCoarseAmbientSquare
    {Wstack Xstack Vstack Ystack : StackInGroupoids.{u}}
    {MW MX MV MY : AlgSpace.{u}}
    (πW : StackInGroupoids.Hom Wstack (ofAlgSpace MW))
    (πV : StackInGroupoids.Hom Vstack (ofAlgSpace MV))
    (πX : StackInGroupoids.Hom Xstack (ofAlgSpace MX))
    (πY : StackInGroupoids.Hom Ystack (ofAlgSpace MY))
    (inclW : StackInGroupoids.Hom Wstack Xstack)
    (inclV : StackInGroupoids.Hom Vstack Ystack)
    (r : StackInGroupoids.Hom Wstack Vstack)
    (p : StackInGroupoids.Hom Xstack Ystack)
    (t : MW ⟶ MV) (jX : MW ⟶ MX) (jY : MV ⟶ MY) (fM : MX ⟶ MY)
    (hInit : ∀ (A : AlgSpace.{u}) (g : StackInGroupoids.Hom Wstack (ofAlgSpace A)),
      ∃! φ : MW ⟶ A,
        Nonempty (Pseudofunctor.StrongTrans.Modification
          (πW.vcomp (ofPresheafHom φ.hom)) g))
    (ht : Nonempty (Pseudofunctor.StrongTrans.Modification
      (πW.vcomp (ofPresheafHom t.hom)) (r.vcomp πV)))
    (hjX : Nonempty (Pseudofunctor.StrongTrans.Modification
      (πW.vcomp (ofPresheafHom jX.hom)) (inclW.vcomp πX)))
    (hjY : Nonempty (Pseudofunctor.StrongTrans.Modification
      (πV.vcomp (ofPresheafHom jY.hom)) (inclV.vcomp πY)))
    (hfM : Nonempty (Pseudofunctor.StrongTrans.Modification
      (πX.vcomp (ofPresheafHom fM.hom)) (p.vcomp πY)))
    (hsq : Nonempty (Pseudofunctor.StrongTrans.Modification
      (inclW.vcomp p) (r.vcomp inclV))) :
    t ≫ jY = jX ≫ fM := by
  let g : StackInGroupoids.Hom Wstack (ofAlgSpace MY) := (inclW.vcomp p).vcomp πY
  have of_comp {A B C : AlgSpace.{u}} (α : A ⟶ B) (β : B ⟶ C) :
      ofPresheafHom (α ≫ β).hom =
        (ofPresheafHom α.hom).vcomp (ofPresheafHom β.hom) :=
    strongTrans_eq_of_modification_ofAlgSpace
      ⟨(CategoryTheory.Pseudofunctor.ofPresheafMapComp α.hom β.hom).hom.as⟩
  have vassoc {F G H : SchPseudofunctor.{u}} {Malg : AlgSpace.{u}}
      (η : F.StrongTrans G) (θ : G.StrongTrans H)
      (ι : H.StrongTrans (ofAlgSpace Malg).toSchPseudofunctor) :
      (η.vcomp θ).vcomp ι = η.vcomp (θ.vcomp ι) :=
    strongTrans_eq_of_modification_ofAlgSpace
      ⟨(CategoryTheory.Pseudofunctor.StrongTrans.associator η θ ι).hom.as⟩
  have whiskR {F G H : SchPseudofunctor.{u}} {η θ : F.StrongTrans G}
      (hηθ : Nonempty (Pseudofunctor.StrongTrans.Modification η θ))
      (ι : G.StrongTrans H) :
      Nonempty (Pseudofunctor.StrongTrans.Modification (η.vcomp ι) (θ.vcomp ι)) :=
    ⟨(CategoryTheory.Pseudofunctor.StrongTrans.whiskerRight ⟨hηθ.some⟩ ι).as⟩
  have whiskL {F G H : SchPseudofunctor.{u}} (η : F.StrongTrans G)
      {θ ι : G.StrongTrans H}
      (hθι : Nonempty (Pseudofunctor.StrongTrans.Modification θ ι)) :
      Nonempty (Pseudofunctor.StrongTrans.Modification (η.vcomp θ) (η.vcomp ι)) :=
    ⟨(CategoryTheory.Pseudofunctor.StrongTrans.whiskerLeft η ⟨hθι.some⟩).as⟩
  have hL : Nonempty (Pseudofunctor.StrongTrans.Modification
      (πW.vcomp (ofPresheafHom (jX ≫ fM).hom)) g) := by
    apply nonempty_modification_trans
    · apply nonempty_modification_of_eq
      calc
        πW.vcomp (ofPresheafHom (jX ≫ fM).hom)
            = πW.vcomp ((ofPresheafHom jX.hom).vcomp (ofPresheafHom fM.hom)) :=
          congrArg πW.vcomp (of_comp jX fM)
        _ = (πW.vcomp (ofPresheafHom jX.hom)).vcomp (ofPresheafHom fM.hom) :=
          (vassoc πW (ofPresheafHom jX.hom) (ofPresheafHom fM.hom)).symm
    · apply nonempty_modification_trans
      · exact whiskR hjX (ofPresheafHom fM.hom)
      · apply nonempty_modification_trans
        · apply nonempty_modification_of_eq
          exact vassoc inclW πX (ofPresheafHom fM.hom)
        · apply nonempty_modification_trans
          · exact whiskL inclW hfM
          · apply nonempty_modification_trans
            · apply nonempty_modification_of_eq
              exact (vassoc inclW p πY).symm
            · exact nonempty_modification_of_eq rfl
  have hR : Nonempty (Pseudofunctor.StrongTrans.Modification
      (πW.vcomp (ofPresheafHom (t ≫ jY).hom)) g) := by
    have hsqRev := nonempty_modification_symm_stack hsq
    apply nonempty_modification_trans
    · apply nonempty_modification_of_eq
      calc
        πW.vcomp (ofPresheafHom (t ≫ jY).hom)
            = πW.vcomp ((ofPresheafHom t.hom).vcomp (ofPresheafHom jY.hom)) :=
          congrArg πW.vcomp (of_comp t jY)
        _ = (πW.vcomp (ofPresheafHom t.hom)).vcomp (ofPresheafHom jY.hom) :=
          (vassoc πW (ofPresheafHom t.hom) (ofPresheafHom jY.hom)).symm
    · apply nonempty_modification_trans
      · exact whiskR ht (ofPresheafHom jY.hom)
      · apply nonempty_modification_trans
        · apply nonempty_modification_of_eq
          exact vassoc r πV (ofPresheafHom jY.hom)
        · apply nonempty_modification_trans
          · exact whiskL r hjY
          · apply nonempty_modification_trans
            · apply nonempty_modification_of_eq
              exact (vassoc r inclV πY).symm
            · exact whiskR hsqRev πY
  exact (hInit MY g).unique hR hL

end HodgeAtoms.Stack
