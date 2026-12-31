module

public import HodgeAtoms.Nodes.Concepts.relative_obstruction_base_change_compatibility
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.is_virtual_fundamental_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.etale_piece_transfer
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.behrend_fantechi_change_base_map
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
import HodgeAtoms.Nodes.«def».stack_layer.representable_open_immersion_is_etale
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.str_app

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.stable_map_relative_pot_on_slice

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

attribute [local instance] smallEtaleHasDerivedCategory

set_option backward.isDefEq.respectTransparency false

local notation "BaseC" => Spec (CommRingCat.of ℂ)
local notation "Ps" Z:max => StackInGroupoids.toSchPseudofunctor Z
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory (F := Ps Y) (G := Ps X)) f g

/-- Evaluate both slice formulas on the second partition. Compatibility of the
chosen relative perfect obstruction theories suffices even when the maps to the base and its structure maps differ. -/
theorem IsVirtualFundamentalClassOnSlice.eq_of_pot_comparison
    (Y : SmoothProjectiveComplexVariety) (d : ℕ)
    [SmoothOfRelativeDimension d Y.structureMap]
    (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (M : StackOver BaseC) {B C U V : StackInGroupoids.{0}}
    (p p' : StackInGroupoids.Hom M.X B) (q q' : StackInGroupoids.Hom C B)
    (π : StackInGroupoids.Hom U M.X) (ρ : StackInGroupoids.Hom U C)
    (π' : StackInGroupoids.Hom V M.X) (ρ' : StackInGroupoids.Hom V C)
    (e : Cell(U, B; π.vcomp p, ρ.vcomp q))
    (e' : Cell(V, B; π'.vcomp p', ρ'.vcomp q'))
    (lift : StackInGroupoids.Hom C (schemeStack BaseC) →
      StackInGroupoids.Hom U (schemeStack Y.scheme) → Prop)
    (lift' : StackInGroupoids.Hom C (schemeStack BaseC) →
      StackInGroupoids.Hom V (schemeStack Y.scheme) → Prop)
    {z w : RationalChowDegreeFamily M.X}
    (hz : IsVirtualFundamentalClassOnSlice Y d n β M p q π ρ e lift z)
    (hw : IsVirtualFundamentalClassOnSlice Y d n β M p' q' π' ρ' e' lift' w)
    (comparePot : ∀
      (D : StableMapRelativePOTData (U := U) Y.structureMap ((n : ℤ) - 3) M p q π ρ e lift)
      (D' : StableMapRelativePOTData (U := V) Y.structureMap ((n : ℤ) - 3) M p' q' π' ρ' e' lift'),
      ∃ (cell : (𝟙 (Ps M.X) ≫ p : Ps M.X ⟶ Ps B) ≅ p' ≫ 𝟙 (Ps B)),
        D.pot.IsBaseChangeCompatible D'.pot (𝟙 (Ps M.X)) (𝟙 (Ps B)) cell) :
    z = w := by
  classical
  obtain ⟨hM, sep, ft, hU, hB, hC, h, b, F, eF, hd, hρ, tr, s, hc, dim, po, hp,
    hF, cq, ⟨pb⟩, hn, tests, ho⟩ := hz
  obtain ⟨_, _, _, hV, _, _, h', b', G, eG, hd', hρ', tr', s', hc', dim', po', hp',
    hG, cq', cp', hn', tests', ho'⟩ := hw
  obtain ⟨a, t, u, bc, proj, H⟩ := ho.2.2.2
  obtain ⟨a', t', u', bc', proj', H'⟩ := ho'.2.2.2
  obtain ⟨⟨P, hP⟩, _, _, _, _, _, _, formula, _⟩ := H
  obtain ⟨⟨Q, hQ⟩, ι, fin, part, hPart, hPr, pieces, formula', _⟩ := H'
  let D : StableMapRelativePOTData (U := U) Y.structureMap ((n : ℤ) - 3) M p q π ρ e lift :=
    ⟨hM, sep, ft, hU, hB, hC, h, b, F, eF, hd, hρ, tr, s, hc, dim, po, hp, a, t, u, P,
      hF, cq, ⟨pb⟩, hn, tests, ho.1, ho.2.1, ho.2.2.1, bc, proj, hP⟩
  let D' : StableMapRelativePOTData (U := V) Y.structureMap ((n : ℤ) - 3) M p' q' π' ρ' e' lift' :=
    ⟨hM, sep, ft, hV, hB, hC, h', b', G, eG, hd', hρ', tr', s', hc', dim', po', hp', a', t', u', Q,
      hG, cq', cp', hn', tests', ho'.1, ho'.2.1, ho'.2.2.1, bc', proj', hQ⟩
  obtain ⟨cell, compat⟩ := comparePot D D'
  obtain ⟨r₁, r₀, T, W, hT⟩ := pieces Q hQ
  let B₁ : StackOver BaseC := ⟨B, b⟩
  let B₂ : StackOver BaseC := ⟨B, b'⟩
  let u : StackOver.Hom M B₁ := Over.homMk p (hom_schemeStack_eq_of_iso pb)
  let ep : Cell(M.X, B; p', p) :=
    (Bicategory.rightUnitor (a := Ps M.X) (b := Ps B) p').symm ≪≫ cell.symm ≪≫
      Bicategory.leftUnitor (a := Ps M.X) (b := Ps B) p
  let v : StackOver.Hom M B₁ := Over.homMk p'
    (hom_schemeStack_eq_of_iso (Bicategory.whiskerRightIso
      (f := p') (g := p) (b := Ps B) (c := Ps (schemeStack BaseC)) ep b ≪≫ pb))
  let v' : StackOver.Hom M B₂ := Over.homMk p' (by rw [← hp']; exact Over.w po')
  let g (i : ι) := (part.piece i).inclusionOver M
  let overMap (D : StackOver BaseC) (f : StackOver.Hom M D) (i : ι) :=
    StackOver.Hom.mk' ((g i).left.vcomp f.left) (fun R x =>
      (StackOver.Hom.str_app f R _).trans (StackOver.Hom.str_app (g i) R x))
  have move (i : ι) :
      ∃ (L : RelativePerfectObstructionTheory (overMap B₁ u i).left (hPart i).1 hB)
        (W₁ : BehrendFantechiConeWitness (E := L) (hPart i) dim (overMap B₁ u i) (r₁ i) (r₀ i)),
        Nonempty (P.Pullback L (g i).left (𝟙 B)
          (Bicategory.rightUnitor ((g i).left ≫ p :
            Ps ((part.piece i).toStackOver M).X ⟶ Ps B)).symm) ∧
        behrendFantechiVirtualClass (hPart i) dim' (overMap B₂ v' i) (T i) (W i) =
          behrendFantechiVirtualClass (hPart i) dim (overMap B₁ u i) L W₁ := by
    obtain ⟨c, hcQ⟩ := compat.restrict_piece (hT i).1
    have change := behrendFantechiVirtualClass_change_base_map (hPart i) dim' dim
      ((g i).left.vcomp p')
      (fun R x => (StackOver.Hom.str_app v' R _).trans (StackOver.Hom.str_app (g i) R x))
      (fun R x => (StackOver.Hom.str_app v R _).trans (StackOver.Hom.str_app (g i) R x))
      (T i) (W i)
    obtain ⟨L, WL, hL, eq⟩ := exists_etale_piece_virtualClass_transfer hM (hPart i) dim u (g i)
      (isRepresentableWith_etale_of_representableOpenImmersion (part.isOpen i))
      (overMap B₁ v i) c P (T i) hcQ
      (behrendFantechiConeWitness_change_base_map (hPart i) dim' dim ((g i).left.vcomp p')
        (fun R x => (StackOver.Hom.str_app v' R _).trans (StackOver.Hom.str_app (g i) R x))
        (fun R x => (StackOver.Hom.str_app v R _).trans (StackOver.Hom.str_app (g i) R x))
        (T i) (W i))
    exact ⟨L, WL, hL, change.trans eq⟩
  choose L WL hL eq using move
  apply RationalChowDegreeFamily.ext
  intro k
  refine (formula ι part hPart hPr P hP r₁ r₀ L WL hL k).trans ?_
  refine Eq.trans ?_ (formula' ι part hPart hPr Q hQ r₁ r₀ T W (fun i => (hT i).1) k).symm
  refine Finset.sum_congr rfl ?_
  intro i _
  apply congrArg
  split
  · exact congrArg _ (eq i).symm
  · rfl

end HodgeAtoms.Stack
