module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.base_change_two_steps.mate_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.base_change_two_steps.mate_generators
import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.SchemeEtaleZariski
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

local notation "SDM" T => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "EtaleRing" P:arg =>
  structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack P))

attribute [local irreducible] etaleZariskiRingedToposMorphism inducedEtaleRingedToposMorphism

/-- Three section comparisons and equality of composite mates determine the
fourth comparison, including the noninvertible coefficient map along b. -/
theorem chartPullbackModels_square {X Y Z B : Scheme.{u}}
    (f : Y ⟶ X) (g : Z ⟶ Y) (b : B ⟶ X) (l : Z ⟶ B)
    (sq : g ≫ f = l ≫ b)
    (P : SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing X)))
    (Q : SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing Y)))
    (R : SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing Z)))
    (S : SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing B)))
    (mf : P ⟶ (Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism (schemeStackMap f)
      (SDM X) (SDM Y))).obj Q)
    (mg : Q ⟶ (Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism (schemeStackMap g)
      (SDM Y) (SDM Z))).obj R)
    (mb : P ⟶ (Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism (schemeStackMap b)
      (SDM X) (SDM B))).obj S)
    (ml : S ⟶ (Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism (schemeStackMap l)
      (SDM B) (SDM Z))).obj R)
    (h : HEq
      (mateComposite (inducedEtaleRingedToposMorphism (schemeStackMap f) (SDM X) (SDM Y))
        (inducedEtaleRingedToposMorphism (schemeStackMap g) (SDM Y) (SDM Z))
        (inducedEtaleRingedToposMorphism (schemeStackMap (g ≫ f)) (SDM X) (SDM Z))
        ((etaleRingedToposTwoCellIso (SDM X) (SDM Z) (eqToIso (schemeStackMap_comp_eq g f))).trans
          (etaleRingedToposCompositionIso (schemeStackMap f) (schemeStackMap g)
            (SDM X) (SDM Y) (SDM Z))) mf mg)
      (mateComposite (inducedEtaleRingedToposMorphism (schemeStackMap b) (SDM X) (SDM B))
        (inducedEtaleRingedToposMorphism (schemeStackMap l) (SDM B) (SDM Z))
        (inducedEtaleRingedToposMorphism (schemeStackMap (l ≫ b)) (SDM X) (SDM Z))
        ((etaleRingedToposTwoCellIso (SDM X) (SDM Z) (eqToIso (schemeStackMap_comp_eq l b))).trans
          (etaleRingedToposCompositionIso (schemeStackMap b) (schemeStackMap l)
            (SDM X) (SDM B) (SDM Z))) mb ml))
    (N : X.Modules) (D : B.Modules) (d : (Scheme.Modules.pullback b).obj N ⟶ D)
    (rX : uliftModulePresheaf.{u+1} X.ringCatSheaf.obj N.val ≅ schemeEtaleZariskiModulePresheaf X P)
    (rY : uliftModulePresheaf.{u+1} Y.ringCatSheaf.obj ((Scheme.Modules.pullback f).obj N).val ≅
      schemeEtaleZariskiModulePresheaf Y Q)
    (rB : uliftModulePresheaf.{u+1} B.ringCatSheaf.obj D.val ≅ schemeEtaleZariskiModulePresheaf B S)
    (rZ : uliftModulePresheaf.{u+1} Z.ringCatSheaf.obj ((Scheme.Modules.pullback l).obj D).val ≅
      schemeEtaleZariskiModulePresheaf Z R)
    (hf : ∀ (W : X.Opens) (x : Γ(N, W)),
      rY.hom.app (op (f ⁻¹ᵁ W)) (ULift.up (f.pullbackSections N W x)) =
        chartMateSection f mf W (rX.hom.app (op W) (ULift.up x)))
    (hb : ∀ (W : X.Opens) (x : Γ(N, W)),
      rB.hom.app (op (b ⁻¹ᵁ W)) (ULift.up (d.app _ (b.pullbackSections N W x))) =
        chartMateSection b mb W (rX.hom.app (op W) (ULift.up x)))
    (hl : ∀ (W : B.Opens) (x : Γ(D, W)),
      rZ.hom.app (op (l ⁻¹ᵁ W)) (ULift.up (l.pullbackSections D W x)) =
        chartMateSection l ml W (rB.hom.app (op W) (ULift.up x))) :
    let k := (Scheme.Modules.pullbackComp g f).hom.app N ≫
      (Scheme.Modules.pullbackCongr sq).hom.app N ≫
      (Scheme.Modules.pullbackComp l b).inv.app N ≫ (Scheme.Modules.pullback l).map d
    ∀ (W : Y.Opens) (x : Γ((Scheme.Modules.pullback f).obj N, W)),
      rZ.hom.app (op (g ⁻¹ᵁ W)) (ULift.up (k.app _ (g.pullbackSections _ W x))) =
        chartMateSection g mg W (rY.hom.app (op W) (ULift.up x)) := by
  intro k
  apply chartMateSection_of_generators g f N _ Q R rY rZ mg k
  intro W x
  have hm := chartMateSection_square f g b l sq P Q R S mf mg mb ml h W
    (rX.hom.app (op W) (ULift.up x))
  rw [← hf, ← hb, ← hl] at hm
  have hv : g ⁻¹ᵁ (f ⁻¹ᵁ W) = l ⁻¹ᵁ (b ⁻¹ᵁ W) := by
    rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, sq]
  have ha := Scheme.Modules.pullbackCompIsoOfCommSq_hom_app_pullbackSectionsLE
    (show CommSq g l f b from ⟨sq⟩) N W _ le_rfl _ le_rfl _ le_rfl hv.le x
  simp only [Scheme.Hom.pullbackSectionsLE_self] at ha
  have ht := l.pullbackSectionsLE_naturality _ (b ⁻¹ᵁ W) _ hv.le d (b.pullbackSections N W x)
  have he := (congrArg (fun z => ((Scheme.Modules.pullback l).map d).app _ z) ha).trans ht
  have he' : k.app (g ⁻¹ᵁ (f ⁻¹ᵁ W)) (g.pullbackSections ((Scheme.Modules.pullback f).obj N) (f ⁻¹ᵁ W) (f.pullbackSections N W x)) =
      l.pullbackSectionsLE D (b ⁻¹ᵁ W) _ hv.le (d.app _ (b.pullbackSections N W x)) := by
    simpa only [k, Scheme.Modules.pullbackCompIsoOfCommSq_hom_app, Category.assoc,
      Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply] using! he
  have hh (O : Z.Opens) (e : O = l ⁻¹ᵁ (b ⁻¹ᵁ W)) :
      HEq (rZ.hom.app (op O) (ULift.up (l.pullbackSectionsLE D (b ⁻¹ᵁ W) O e.le
        (d.app _ (b.pullbackSections N W x)))))
        (rZ.hom.app (op (l ⁻¹ᵁ (b ⁻¹ᵁ W))) (ULift.up (l.pullbackSections D (b ⁻¹ᵁ W)
          (d.app _ (b.pullbackSections N W x))))) := by
    subst O
    rw [Scheme.Hom.pullbackSectionsLE_self]
  erw [he']
  exact eq_of_heq ((hh _ hv).trans hm.symm)

end HodgeAtoms.Stack
