module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_mixed_chern
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_order_filtration
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_fixed_divisor_word

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_cap_zero_of_integral

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_marked_overlap
import TauCeti.AlgebraicGeometry.IdealSheaf.Comap
import TauCeti.AlgebraicGeometry.IdealSheaf.Pullback

public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory Opposite Limits TopologicalSpace
open HodgeAtoms.Stack TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped MonObj MonoidalCategory

namespace HodgeAtoms

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "T₀" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)

theorem contact_exact_frame
    (X : SmoothProjectiveComplexVariety) (act : ModObj (T₀).X X.over)
    (n : ℕ) (β : IntegralSingularHomology 2 (ComplexPoint X.over))
    (D : X.over.left.IdealSheafData) (hD : D.IsEffectiveCartier)
    (lin : @CoherentLinearizationGeneral S (T₀).X inferInstance X.over.left X.over.hom act
      hD.toInvertibleSheaf.dual.obj)
    (hlin : ContactCartierLinearization X.over.hom act D hD lin) :
    let a₀ := act
    let lifted : ModObj (T).X X.over := Mod.scalarRestriction contactTorusTransport.hom.hom X.over
    let hT : IsSplitTorusOver T :=
      ⟨ULift (Fin 1), inferInstance, ⟨(splitTorusOverSpecIso ℂ _).symm⟩⟩
    let X₀ := stableMapEquivariantChowStack X T hT (n+1) β (𝟙 T)
    let q := stackActionQuotientForget T X₀.stack X₀.action
    let Q := (stackActionQuotient T X₀.stack X₀.action).X
    let Z := schemeActionEquivariantChowStack T X.over (𝟙 T)
    let evQ := stackActionQuotientMap T X₀.stack Z.stack X₀.action Z.action
      (stableMapChowEvaluation X T hT (n+1) β (𝟙 T) (Fin.last n))
    let M := StackOver.ofSlice X₀.stack.val X₀.stack.property.1 X₀.stack.property.2
    ∀ B : StackFiniteLocallyFreeModule (stackActionQuotient T Z.stack Z.action).X,
      ContactTargetChart contactTorusTransport X.over hD.toInvertibleSheaf.dual lin B →
    ∀ (u : StackInGroupoids.Hom M.X Q)
      (t : StackInGroupoids.Hom (schemeStack S) (quotientStackOver (T).X (Over.mk (𝟙 S))).X),
      IsTwoCartesian u M.toBase q.left t →
      (∀ (U : Scheme.{0}) (x : U ⟶ S),
        ∃ e : (sliceExtensionTotalComparison (quotientSlice (T).X (Over.mk (𝟙 S)))).obj
              ⟨U, (t.app ⟨op U⟩).toFunctor.obj ⟨⟨x⟩⟩⟩ ≅ (trivialTorsorFunctor T).obj (Over.mk x),
          ∃ h, (totalProj (quotientSlice (T).X (Over.mk (𝟙 S)))).map e.hom = eqToHom h) →
      ContactAtlasLift T X₀.stack X₀.action u →
      ∀ (L : StackFiniteLocallyFreeModule Q),
        IsStableMapQuotientMarkedLine X T hT (n+1) β (𝟙 T) (Fin.last n) L →
      ∀ (k : ℕ) (E : Scheme.{0}) [IsReduced E] (x : M.X.toSchPseudofunctor.obj ⟨op E⟩),
        (∀ t : E,
          let v := x.1
          let m := v.fiber.obj.of.obj
          let H := fun j => HasContactOrderGe m.curve (Fin.last n)
            (m.map ≫ pullback.fst X.over.hom v.base.hom) D j (eqToHom x.2.symm t)
          (0 < k → H k) ∧ ¬ H (k + 1)) →
      let y := (Pseudofunctor.CoGrothendieck.map u).obj ⟨E, x⟩
      let R := stackFiniteLocallyFree_tensor (stackFiniteLocallyFree_pullback evQ.left B)
        (stackLineNatPow L k)
      ∃ s : R.carrier.val.obj (op y),
        (∀ (w : Q.toSchPseudofunctor.CoGrothendieck) (a b : w ⟶ y),
          R.carrier.val.map a.op s = R.carrier.val.map b.op s) ∧
        ∀ (K : Type) [Field K] (z : Q.toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of K))⟩)
          (a : (⟨Spec (CommRingCat.of K), z⟩ : Q.toSchPseudofunctor.CoGrothendieck) ⟶ y),
          R.carrier.val.map a.op s ≠ 0 := by
  intro a₀ lifted hT X₀ q Q Z evQ M B hB u t sq ht ha L hL k E red x hx y R
  obtain ⟨P, f, he, charts⟩ :=
    contact_marked_overlap X act n β D hD lin hlin B hB u t sq ht ha L hL k E x hx
  obtain ⟨Ω, s, hs, hle, hiso⟩ := contactJet_iso_of_exact_order P (Fin.last n) f D hD k he
  obtain ⟨e, d, trans⟩ := charts Ω s hs
  let J := (P.marking (Fin.last n)).ker.comap Ω.ι
  have hJ : J.IsEffectiveCartier :=
    (P.isRelativeEffectiveCartier_ker_marking (Fin.last n)).isEffectiveCartier.comap Ω.ι
  have hp := Scheme.IdealSheafData.comap_pow (P.marking (Fin.last n)).ker Ω.ι k
  revert hle
  rw [hp]
  intro hle hiso
  let j := D.pullbackSheafHom (Ω.ι ≫ f) ≫ (D.comap (Ω.ι ≫ f)).sheafHomOfLE hle
  have hj : j ≫ (J ^ k).sheafι =
      (Scheme.Modules.pullback (Ω.ι ≫ f)).map D.sheafι ≫
        (Scheme.Modules.pullbackObjUnitIso (Ω.ι ≫ f)).hom := by
    dsimp only [j, J]
    rw [Category.assoc, Scheme.IdealSheafData.sheafHomOfLE_sheafι,
      Scheme.IdealSheafData.pullbackSheafHom_sheafι]
  have hjet : IsIso ((Scheme.Modules.pullback s).map j) := hiso
  obtain ⟨Dk, power⟩ := contact_power_frame_of_cartier L y s J hJ d k
  let N := stackFiniteLocallyFree_pullback evQ.left B
  refine contact_tensor_frame_of_pair N (stackLineNatPow L k) y _ e
    (asIso ((Scheme.Modules.pullback s).map j) ≪≫ Dk) ?_
  intro w a b
  obtain ⟨V, v, p, r, h₁, h₂, i, l, hm, hi, hl, pairing, line⟩ := trans w a b
  obtain ⟨l', hl', line'⟩ := power w a b V v p r h₁ h₂ l hl line
  have hc := contact_jet_commutes s v h₁ h₂ _ _ j hj i l' hi hl' (hm k)
  refine ⟨contactAlongMark s v h₁ h₂ i, pairing, ?_⟩
  dsimp only [Iso.trans_hom, asIso_hom]
  rw [(Scheme.Modules.pullback a.base).map_comp, (Scheme.Modules.pullback b.base).map_comp, Category.assoc, line', ← Category.assoc, hc,
    Category.assoc, Category.assoc]

end HodgeAtoms
