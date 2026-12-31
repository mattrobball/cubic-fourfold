module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Coalgebra.Comodule.Preadditive
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.coaction_fork

public noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open TauCeti (ComoduleCat)
open TauCeti.Comodule
open scoped TensorProduct

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false in
/-- After restriction to a chart preserving equalizers, a functor defined as the equalizer of two natural transformations on comodules is naturally the scalar extension of the underlying vector spaces if the restricted pair identifies with coaction and comultiplication in a trivial frame. -/
theorem comoduleDescentTrivialization
    {K H : Type} [Field K] [AddCommGroup H] [Module K H] [Coalgebra K H]
    {C E : Type*} [Category C] [Category E] [HasEqualizers C]
    {A B : ComoduleCat.{0,0,0} K H ⥤ C} (f g : A ⟶ B)
    (P : C ⥤ E) [PreservesLimitsOfShape WalkingParallelPair P]
    (G : ModuleCat.{0} K ⥤ E) :
    let U := forget₂ (ComoduleCat.{0,0,0} K H) (ModuleCat.{0} K)
    let R := tensorRight (ModuleCat.of K H)
    let Δ := Coalgebra.comul (R := K) (A := H)
    ∀ (e : U ⋙ R ⋙ G ≅ A ⋙ P)
      (d : ∀ V, G.obj (R.obj (R.obj (U.obj V))) ≅ P.obj (B.obj V)),
      (∀ V, e.hom.app V ≫ P.map (f.app V) =
        G.map (ModuleCat.ofHom ((coact (R := K) (C := H) (M := V)).rTensor H)) ≫
          (d V).hom) →
      (∀ V, e.hom.app V ≫ P.map (g.app V) =
        G.map (ModuleCat.ofHom ((TensorProduct.assoc K V H H).symm.toLinearMap ∘ₗ
          Δ.lTensor V)) ≫ (d V).hom) →
      Nonempty (equalizer f g ⋙ P ≅ U ⋙ G) := by
  intro U R Δ e d hf hg
  let ρ (V : ComoduleCat.{0,0,0} K H) : U.obj V ⟶ R.obj (U.obj V) :=
    ModuleCat.homEquiv.symm (coact (R := K) (C := H) (M := V))
  let i (V : ComoduleCat.{0,0,0} K H) := G.map (ρ V) ≫ e.hom.app V
  let F := equalizer f g
  let j := equalizer.ι f g
  have hl (V : ComoduleCat.{0,0,0} K H) :
      ∃ a : G.obj (U.obj V) ≅ P.obj (F.obj V),
        a.hom ≫ P.map (j.app V) = i V := by
    obtain ⟨s⟩ := comoduleCoactionSplitEqualizer (K := K) (H := H) (V := V)
    let t := s.map G
    have hi : i V ≫ P.map (f.app V) = i V ≫ P.map (g.app V) := by
      unfold i
      rw [Category.assoc, Category.assoc, hf, hg, ← Category.assoc, ← Category.assoc]
      exact congrArg (fun l => l ≫ (d V).hom) t.condition
    let c := Fork.ofι (i V) hi
    let hc : IsLimit c := Fork.isLimitOfIsos _ t.isEqualizer c (e.app V) (d V)
      (Iso.refl _) (hf V) (hg V) (by exact Category.id_comp _)
    let ev := (evaluation (ComoduleCat.{0,0,0} K H) C).obj V
    let hc' := isLimitForkMapOfIsLimit (ev ⋙ P) (equalizer.condition f g)
      (equalizerIsEqualizer f g)
    exact ⟨hc.conePointUniqueUpToIso hc',
      hc.conePointUniqueUpToIso_hom_comp hc' WalkingParallelPair.zero⟩
  choose a ha using hl
  refine ⟨(NatIso.ofComponents a ?_).symm⟩
  intro V W k
  have hρ : U.map k ≫ ρ W = ρ V ≫ R.map (U.map k) := by
    apply ModuleCat.hom_ext
    exact k.map_coact.symm
  have hj : Mono (P.map (j.app W)) := by
    let ev := (evaluation (ComoduleCat.{0,0,0} K H) C).obj W
    exact mono_of_isLimit_fork (isLimitForkMapOfIsLimit (ev ⋙ P)
      (equalizer.condition f g) (equalizerIsEqualizer f g))
  apply (cancel_mono (P.map (j.app W))).mp
  change (G.map (U.map k) ≫ (a W).hom) ≫ _ = ((a V).hom ≫ P.map (F.map k)) ≫ _
  rw [Category.assoc, ha, Category.assoc, ← P.map_comp, j.naturality, P.map_comp,
    ← Category.assoc (a V).hom, ha]
  unfold i
  rw [← Category.assoc, ← G.map_comp, hρ, G.map_comp, Category.assoc, Category.assoc]
  exact congrArg (fun l => G.map (ρ V) ≫ l) (e.hom.naturality k)

end HodgeAtoms
