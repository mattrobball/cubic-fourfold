module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.bt_units

import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.scheme_stack_arrows
public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option quotPrecheck false
variable (k : Type u) [Field k]
local notation "σ" => ULift (Fin 1)
local notation "S" => Spec (CommRingCat.of k)
local notation "T" => TauCeti.SplitTorus.groupScheme k σ
local notation "BT" => quotientStackOver (T).X (Over.mk (𝟙 S))
local notation "BG" => quotientSlice (T).X (Over.mk (𝟙 S))

local notation "M" => Pseudofunctor.CoGrothendieck.map

set_option backward.isDefEq.respectTransparency false in
/-- Transport the marking of the distinguished point of BT along
the section comparison, keeping the base map fixed. -/
theorem bigJFixed_section_mark {A B : StackInGroupoids.{u}}
    {j : StackInGroupoids.Hom B A} {q : StackInGroupoids.Hom A (BT).X}
    (r : StackInGroupoids.Hom B (schemeStack S))
    (t : StackInGroupoids.Hom (schemeStack S) (BT).X)
    (θ : (show B.toSchPseudofunctor ⟶ (BT).X.toSchPseudofunctor from j.vcomp q) ≅ r.vcomp t)
    (ht : ∀ (U : Scheme.{u}) (x : U ⟶ S),
      ∃ e : (sliceExtensionTotalComparison BG).obj
        ⟨U, (t.app ⟨op U⟩).toFunctor.obj ⟨⟨x⟩⟩⟩ ≅ (trivialTorsorFunctor T).obj (Over.mk x),
      ∃ h, (totalProj BG).map e.hom = eqToHom h)
    (x : B.toSchPseudofunctor.CoGrothendieck) :
    let z := (M q).obj ((M j).obj x)
    ∃ (b : z.base ⟶ S) (e : (ΩBT' T).obj z ≅ (trivialTorsorFunctor T).obj (Over.mk b)),
      ∃ h, (totalProj BG).map e.hom = eqToHom h := by
  intro z
  obtain ⟨i, hi⟩ := exists_iso_map_comp j q r t θ
  let w := (M t).obj ((M r).obj x)
  let d : z ≅ w := i.app x
  have hb : d.hom.base = 𝟙 x.base := by
    change (i.hom.app x).base = _
    rw [hi]
    rfl
  let b := ((M r).obj x).fiber.down.as
  obtain ⟨e, h, he⟩ := ht x.base b
  have hd : (totalProj BG).map ((ΩBT' T).map d.hom) =
      eqToHom (z.fiber.2.trans w.fiber.2.symm) := by
    apply (cancel_epi (eqToHom z.fiber.2.symm)).mp
    apply (cancel_mono (eqToHom w.fiber.2)).mp
    rw [Category.assoc, Category.assoc, eqToHom_trans, eqToHom_trans]
    exact (ΩBT'_map_base_left T d.hom).trans hb
  refine ⟨b, (ΩBT' T).mapIso d ≪≫ e, (z.fiber.2.trans w.fiber.2.symm).trans h, ?_⟩
  rw [Iso.trans_hom, Functor.map_comp, Functor.mapIso_hom, hd, he, eqToHom_trans]

end HodgeAtoms
