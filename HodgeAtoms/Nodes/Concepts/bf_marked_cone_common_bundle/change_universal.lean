module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.algebraic_vector_bundle_total_space_zero_section
import HodgeAtoms.Nodes.def.stack_layer.stack_over.hom_public.Hom
import HodgeAtoms.Nodes.def.chow.virtual_localization.conormal_surjection_pullback_public.bundlePullbackMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.nodal_virtual_class_bundle_equiv_helpers

public section

open CategoryTheory Opposite TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck (map map_id_eq)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Change the universal section of a bundle chart by a fibrewise equivalence
strictly over the base. The section formula uses only transport in the base. -/
theorem bundleTotal_changeUniversal {X : StackInGroupoids.{u}} {hX : IsDeligneMumford X}
    {r : ℕ} {E : StackFiniteLocallyFreeModule X}
    (V V' : AlgebraicVectorBundleTotalSpaceZeroSection X hX r E) :
    ∃ u : StackInGroupoids.Hom V.total V'.total,
      u.IsFiberwiseEquiv ∧ u.vcomp V'.proj = V.proj ∧
      ∀ y : V.total.toSchPseudofunctor.CoGrothendieck,
        ∃ h : (map V'.proj).obj ((map u).obj y) = (map V.proj).obj y,
          V'.universal.1 (op ((map u).obj y)) =
            (E.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat).map (eqToHom h).op
              (V.universal.1 (op y)) := by
  let F := E.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat
  have unit (G : X.toSchPseudofunctor.CoGrothendieck ⥤ X.toSchPseudofunctor.CoGrothendieck)
      (hG : G = 𝟭 _) :
      ∃ τ : F ≅ G.op ⋙ F, ∀ (x : X.toSchPseudofunctor.CoGrothendieck) (z : F.obj (op x)),
        τ.hom.app (op x) z = F.map (eqToHom (Functor.congr_obj hG x)).op z := by
    subst G
    refine ⟨(Functor.leftUnitor F).symm, fun x z => ?_⟩
    change z = F.map (𝟙 (op x)) z
    rw [F.map_id]
    rfl
  have transport {a b c : X.toSchPseudofunctor.CoGrothendieck}
      (p : a = b) (q : b = c) (z : F.obj (op c)) :
      F.map (eqToHom p).op (F.map (eqToHom q).op z) =
        F.map (eqToHom (p.trans q)).op z := by
    subst p q
    simp
  let g : StackInGroupoids.Hom X X := Pseudofunctor.StrongTrans.id X.toSchPseudofunctor
  have hg : map g = 𝟭 _ := map_id_eq X.toSchPseudofunctor
  obtain ⟨τ, hτ⟩ := unit (map g) hg
  obtain ⟨u, sq, hu, hsec⟩ := exists_bundleTotal_map_universal hX hX E E V' V g τ
  have he : u.IsFiberwiseEquiv :=
    isFiberwiseEquiv_of_isTwoCartesian_bottom sq (StackInGroupoids.Hom.isFiberwiseEquiv_id X)
  have proj : V.proj.vcomp g = V.proj :=
    Category.comp_id (obj := StackInGroupoids.{u}) (show V.total ⟶ X from V.proj)
  refine ⟨u, he, hu.trans proj, fun y => ?_⟩
  obtain ⟨p, hp⟩ := hsec y
  let q : (map g).obj ((map V.proj).obj y) = (map V.proj).obj y :=
    Functor.congr_obj hg _
  refine ⟨p.trans q, hp.trans ?_⟩
  exact (congrArg (fun z => F.map (eqToHom p).op z)
    (hτ ((map V.proj).obj y) (V.universal.1 (op y)))).trans
      (transport p q (V.universal.1 (op y)))

end HodgeAtoms.Stack
