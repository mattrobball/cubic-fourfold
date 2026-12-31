module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.tower_section
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.face_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_simplicial_map_public.cotangentSheafGenerator.api
public import Mathlib.AlgebraicTopology.SimplicialObject.ChainHomotopy
public noncomputable section
open CategoryTheory Opposite AlgebraicTopology
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe w
variable {C : Type w} [SmallCategory C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
open PresheafCotangent CocycleSections

/-- The negative cocycle value of the degree-zero prism equals to the difference of the two endpoint potentials modulo degree-two boundaries. -/
theorem cotangentPrism_faces {A B : Sheaf J CommRingCat.{w}} (φ : A ⟶ B)
    (S : SimplicialObject (Over (Under.mk (Sheaf.homEquiv φ)))) :
    let T := presheafCotangentAugmentedStages (Sheaf.homEquiv φ)
    let K := (alternatingFaceMapComplex _).obj (cotangentSimplicialModuleOfSheafMap φ)
    let L := cotangentCochainComplexOfSheafMap φ
    let e := (K.extendXIso ComplexShape.embeddingDownNat
      (show ComplexShape.embeddingDownNat.f 1 = -1 by rfl)).inv
    let γ := e ≫ L.pOpcycles (-1)
    let n := op (SimplexCategory.mk 0)
    ∀ {f g : S ⟶ T} (H : SimplicialObject.Homotopy f g) (V : C)
      (x : (S.obj n).left.right.obj (op V)),
      -cocycleValue γ V ((H.h (0 : Fin 1)).left.right.app (op V) x) =
      cocycleValue γ V (MvPolynomial.X ((f.app n).left.right.app (op V) x)) -
      cocycleValue γ V (MvPolynomial.X ((g.app n).left.right.app (op V) x)) := by
  intro T K L e γ n f g H V x
  have hγ : K.d 2 1 ≫ γ = 0 := by
    have h := (K.extend ComplexShape.embeddingDownNat).d_pOpcycles (-2) (-1)
    have h₂ : ComplexShape.embeddingDownNat.f 2 = -2 := rfl
    have h₁ : ComplexShape.embeddingDownNat.f 1 = -1 := rfl
    rw [K.extend_d_eq ComplexShape.embeddingDownNat h₂ h₁, Category.assoc, Category.assoc] at h
    apply (cancel_epi (K.extendXIso ComplexShape.embeddingDownNat h₂).hom).mp
    rw [Limits.comp_zero]
    exact h
  let k := H.h (0 : Fin 1)
  let y := k.left.right.app (op V) x
  have h₀ : k ≫ T.map (SimplexCategory.δ (0 : Fin 2)).op = g.app n :=
    H.h_zero_comp_δ_zero 0
  have h₁ : k ≫ T.map (SimplexCategory.δ (1 : Fin 2)).op = f.app n :=
    H.h_last_comp_δ_last 0
  have hz (i : Fin 2) (l : S ⟶ T)
      (hl : k ≫ T.map (SimplexCategory.δ i).op = l.app n) :
      (T.map (SimplexCategory.δ i).op).left.right.app (op V) y =
        (l.app n).left.right.app (op V) x :=
    congrArg (fun m : S.obj n ⟶ T.obj n => m.left.right.app (op V) x) hl
  have hz₀ := hz 0 g h₀
  have hz₁ := hz 1 f h₁
  change -cocycleValue γ V y = _
  rw [cocycleValue_boundary γ hγ V y, neg_sub]
  dsimp only [T] at hz₀ hz₁
  rw [hz₀, hz₁]

/-- The signed degree-zero prism evaluates to the difference of the two endpoint potentials modulo degree-two boundaries. -/
theorem cotangentPrism_value {A B : Sheaf J CommRingCat.{w}} (φ : A ⟶ B)
    (S : SimplicialObject (Over (Under.mk (Sheaf.homEquiv φ)))) :
    let T := presheafCotangentAugmentedStages (Sheaf.homEquiv φ)
    let F := augmentedDifferentials (Sheaf.homEquiv φ)
    let N := T ⋙ F
    let K := (alternatingFaceMapComplex _).obj (cotangentSimplicialModuleOfSheafMap φ)
    let L := cotangentCochainComplexOfSheafMap φ
    let e := (K.extendXIso ComplexShape.embeddingDownNat
      (show ComplexShape.embeddingDownNat.f 1 = -1 by rfl)).inv
    let γ := e ≫ L.pOpcycles (-1)
    let n := op (SimplexCategory.mk 0)
    ∀ {f g : S ⟶ T} (H : SimplicialObject.Homotopy f g) (V : C)
      (x : (S.obj n).left.right.obj (op V)),
      (L.pOpcycles (-1)).val.app (op V)
        ((towerCochainSection B N 1).app (op V)
          ((-F.map (H.h (0 : Fin 1))).app (op V) (generator (S.obj n) (op V) x))) =
      cocycleValue γ V (MvPolynomial.X ((f.app n).left.right.app (op V) x)) -
      cocycleValue γ V (MvPolynomial.X ((g.app n).left.right.app (op V) x)) := by
  intro T F N K L e γ n f g H V x
  let k := H.h (0 : Fin 1)
  let y := k.left.right.app (op V) x
  have hv : (towerCochainSection B N 1).app (op V)
      ((F.map k).app (op V) (generator (S.obj n) (op V) x)) =
      e.val.app (op V) (cotangentSheafGenerator φ 1 V y) := by
    refine (congrArg ((towerCochainSection B N 1).app (op V))
      (augmentedModuleMap_generator k (op V) x)).trans ?_
    rw [towerCochainSection_eq]
    exact congrArg (e.val.app (op V)) (cotangentSheafGenerator_eq φ 1 V y).symm
  change (L.pOpcycles (-1)).val.app (op V)
    ((towerCochainSection B N 1).app (op V)
      (-((F.map k).app (op V) (generator (S.obj n) (op V) x)))) = _
  have hn (z : (L.X (-1)).val.obj (op V)) := map_neg ((L.pOpcycles (-1)).val.app (op V)).hom z
  rw [map_neg, hv]
  refine (hn _).trans ?_
  refine (congrArg Neg.neg (cocycleValue_eq γ V y).symm).trans ?_
  exact cotangentPrism_faces φ S H V x
end HodgeAtoms.Stack
