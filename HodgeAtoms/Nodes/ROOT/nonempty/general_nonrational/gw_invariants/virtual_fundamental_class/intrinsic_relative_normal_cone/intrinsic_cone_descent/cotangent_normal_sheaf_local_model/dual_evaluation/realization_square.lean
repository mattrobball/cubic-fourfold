module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.pullback_cochain_dual
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.complex_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction.ringed_topos_pullback_cochain_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.monoidal_internal_dual_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_square_map_public.ringedToposDerivedPullbackSquareIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_square_map_public.ringedToposDerivedPullbackSquareIso.cochain
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.complex_square.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.cochain_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.natural
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.restrict_evaluation

/-! # The realization of a derived dual by a signed dual restricts along a square

Let `h : R ⟶ R'` be the morphism along which a complex `P` is realized, and restrict along the
square `f ≫ g = h ≫ f'`. The realization of the derived dual of `Lh^* P` by the pullback of the signed
dual of `P` restricts to the realization given by the restriction of `P`. -/

public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite
open CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)

set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

namespace HodgeAtoms.Stack

universe w

variable {C D C' D' : Type w}
  [SmallCategory C] [SmallCategory D] [SmallCategory C'] [SmallCategory D']
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  {J' : GrothendieckTopology C'} {K' : GrothendieckTopology D'}
  {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
  {R' : Sheaf J' CommRingCat.{w}} {S' : Sheaf K' CommRingCat.{w}}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [J'.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [K'.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify J' AddCommGrpCat.{w}] [J'.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify K' AddCommGrpCat.{w}] [K'.WEqualsLocallyBijective AddCommGrpCat.{w}]
  (f : RingedToposMorphism R S) (f' : RingedToposMorphism R' S')
  (h : RingedToposMorphism R R') (g : RingedToposMorphism S S')
  (e : RingedToposMorphism.Iso (f.comp g) (h.comp f'))

/-- Rearrangement of the comparison around a square when the complex on the third corner is replaced
by an isomorphic one. -/
private theorem square_replace {A : Type*} [Category* A] {M M₁ M₂ N₀ N₁ N₁' N₂ N₂' : A}
    {a : M ⟶ M₁} {b : M₁ ⟶ M₂} {s : M ⟶ N₀} {c : N₀ ⟶ N₁} {d : N₁ ⟶ N₂} {t : N₂ ⟶ M₂}
    {i : N₁ ⟶ N₁'} {d' : N₁' ⟶ N₂'} {j : N₂ ⟶ N₂'} {j' : N₂' ⟶ N₂} (h₁ : a ≫ b = s ≫ c ≫ d ≫ t)
    (h₂ : i ≫ d' = d ≫ j) (h₃ : j ≫ j' = 𝟙 _) :
    a ≫ b = (s ≫ c ≫ i) ≫ d' ≫ j' ≫ t := by
  rw [h₁]
  simp only [Category.assoc]
  rw [reassoc_of% h₂, reassoc_of% h₃]

/-- The comparison around a square of ringed topoi of the pullback of the signed dual of `P`, with
the pullback of `P` along one side replaced by an isomorphic complex `P'`. -/
theorem pullbackCochainDualComparison_square_iso
    [(modulePullback R S f).Additive] [(modulePullback R' S' f').Additive]
    [(modulePullback R R' h).Additive] [(modulePullback S S' g).Additive]
    (P : CochainComplex (SheafOfModules.{w} (ringCatSheaf R)) ℤ)
    (P' : CochainComplex (SheafOfModules.{w} (ringCatSheaf S)) ℤ)
    (r : ((modulePullback R S f).mapHomologicalComplex (ComplexShape.up ℤ)).obj P ≅ P') :
    let σ := (modulePullbackCompIso h f').symm ≪≫
      (modulePullbackTwoIso.{w} (R := R) (S := S') (f := f.comp g) (f' := h.comp f') e).symm ≪≫
        modulePullbackCompIso f g
    let σc := mapCochainSquare σ.hom
    let Fh := (modulePullback R R' h).mapHomologicalComplex (ComplexShape.up ℤ)
    let Ff' := (modulePullback R' S' f').mapHomologicalComplex (ComplexShape.up ℤ)
    let Fg := (modulePullback S S' g).mapHomologicalComplex (ComplexShape.up ℤ)
    Ff'.map (pullbackCochainDualComparison R R' h P) ≫
        pullbackCochainDualComparison R' S' f' (Fh.obj P) =
      (σc.app ((sheafCochainDual R).obj (op P)) ≫
        Fg.map (pullbackCochainDualComparison R S f P) ≫
          Fg.map ((sheafCochainDual S).map r.inv.op)) ≫
        pullbackCochainDualComparison S S' g P' ≫
          (sheafCochainDual S').map (σc.app P ≫ Fg.map r.hom).op := by
  intro σ σc Fh Ff' Fg
  have h₃ : (sheafCochainDual S').map (Fg.map r.inv).op ≫ (sheafCochainDual S').map (Fg.map r.hom).op =
      𝟙 _ := by
    rw [← Functor.map_comp, ← op_comp, ← Functor.map_comp, r.hom_inv_id, CategoryTheory.Functor.map_id, op_id,
      CategoryTheory.Functor.map_id]
  exact (square_replace (pullbackCochainDualComparison_square f f' h g e P)
    (pullbackCochainDualComparison_naturality S S' g r.inv) h₃).trans
      (congrArg (fun t => _ ≫ _ ≫ t) ((sheafCochainDual S').map_comp _ _).symm)

variable
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R'))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S'))]

/-- The image under a functor of an equality between a composite of two and one of three maps. -/
private theorem map_square_comp {A B : Type*} [Category* A] [Category* B] (F : A ⥤ B)
    {M M₁ M₂ N₀ N₁ : A} {a : M ⟶ M₁} {b : M₁ ⟶ M₂} {s : M ⟶ N₀} {c : N₀ ⟶ N₁} {d : N₁ ⟶ M₂}
    (h : a ≫ b = s ≫ c ≫ d) : F.map a ≫ F.map b = F.map s ≫ F.map c ≫ F.map d := by
  rw [← F.map_comp, h, F.map_comp, F.map_comp]

/-- Rearrangement of the comparison of derived pullbacks around a square. -/
private theorem derived_replace {A : Type*} [Category* A] {M M₁ M₂ N₀ N₁ N₂ N₁' N₂' W₁ W₂ : A}
    {s : M ⟶ N₀} {y : N₀ ⟶ N₁} {z : N₁ ⟶ N₂} {m : M ⟶ M₁} {n : M₁ ⟶ M₂} {a : M₂ ⟶ W₁}
    {b : W₁ ⟶ W₂} {c : W₂ ⟶ N₂} {k : N₁ ⟶ N₁'} {z' : N₁' ⟶ N₂'} {l : N₂ ⟶ N₂'} {t : M₂ ⟶ N₂'}
    {y' : N₀ ⟶ N₁'} (h₁ : s ≫ y ≫ z = (m ≫ n) ≫ a ≫ b ≫ c) (h₂ : k ≫ z' = z ≫ l)
    (h₃ : t = (a ≫ b ≫ c) ≫ l) (h₄ : y' = y ≫ k) : m ≫ n ≫ t = (s ≫ y') ≫ z' := by
  subst h₃ h₄
  simp only [Category.assoc] at h₁ ⊢
  rw [h₂, reassoc_of% h₁]

/-- The comparison of derived pullbacks of `P` around a square, composed with the maps from the
derived to the termwise pullbacks, when the pullback of `P` along one side is replaced by an
isomorphic complex `P'`. -/
theorem ringedToposDerivedPullbackSquareIso_cochain_iso
    [(modulePullback R S f).Additive] [(modulePullback R' S' f').Additive]
    [(modulePullback R R' h).Additive] [(modulePullback S S' g).Additive]
    (P : CochainComplex (SheafOfModules.{w} (ringCatSheaf R)) ℤ)
    (P' : CochainComplex (SheafOfModules.{w} (ringCatSheaf S)) ℤ)
    (r : ((modulePullback R S f).mapHomologicalComplex (ComplexShape.up ℤ)).obj P ≅ P') :
    let σ := (modulePullbackCompIso h f').symm ≪≫
      (modulePullbackTwoIso.{w} (R := R) (S := S') (f := f.comp g) (f' := h.comp f') e).symm ≪≫
        modulePullbackCompIso f g
    let σc := mapCochainSquare σ.hom
    let Fh := (modulePullback R R' h).mapHomologicalComplex (ComplexShape.up ℤ)
    let Fg := (modulePullback S S' g).mapHomologicalComplex (ComplexShape.up ℤ)
    (ringedToposTotalLeftPullback R' S' f').map ((ringedToposPullbackCochainComparison R R' h).app P) ≫
        (ringedToposPullbackCochainComparison R' S' f').app (Fh.obj P) ≫
          DerivedCategory.Q.map (σc.app P ≫ Fg.map r.hom) =
      ((ringedToposDerivedPullbackSquareIso f f' h g e).hom.app (DerivedCategory.Q.obj P) ≫
        (ringedToposTotalLeftPullback S S' g).map
          ((ringedToposPullbackCochainComparison R S f).app P ≫ DerivedCategory.Q.map r.hom)) ≫
        (ringedToposPullbackCochainComparison S S' g).app P' := by
  intro σ σc Fh Fg
  let _ : (modulePullback R S' (f.comp g)).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso R S' (f.comp g)).choose
  let _ : (modulePullback R S' (h.comp f')).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso R S' (h.comp f')).choose
  have h₃ : σc.app P =
      (NatIso.mapHomologicalComplex (modulePullbackCompIso h f') (ComplexShape.up ℤ)).inv.app P ≫
        (NatIso.mapHomologicalComplex (modulePullbackTwoIso.{w} (R := R) (S := S')
          (f := f.comp g) (f' := h.comp f') e) (ComplexShape.up ℤ)).inv.app P ≫
        (NatIso.mapHomologicalComplex (modulePullbackCompIso f g) (ComplexShape.up ℤ)).hom.app P :=
    mapCochainSquare_app_comp₃ (modulePullbackCompIso h f').inv
      (modulePullbackTwoIso.{w} (R := R) (S := S') (f := f.comp g) (f' := h.comp f') e).inv
      (modulePullbackCompIso f g).hom P
  refine derived_replace (ringedToposDerivedPullbackSquareIso_cochain f f' h g e P)
    ((ringedToposPullbackCochainComparison S S' g).naturality r.hom) ?_
    (Functor.map_comp _ _ _)
  rw [h₃, Functor.map_comp, Functor.map_comp, Functor.map_comp]
  rfl

/-- Let `X` be a complex over `R'` and `Z` a complex over `S'` with a map `q` from the termwise pullback
of `X` to `Z`, let `X₀` and `Z₀` be complexes with maps to the signed duals of `X` and `Z`, and let `w`
be a map from the pullback of `X₀` to `Z₀` which corresponds to the signed dual of `q`. Let `Y` and `Y'`
be objects with maps to `X` and `Z` in the derived categories and `b` a map from the derived pullback
of `Y` to `Y'` which corresponds to `q`. Then the derived pullback of the map from `X₀` to the dual of `Y`
given by the evaluation map of `X` is the map from `Z₀` to the dual of `Y'` given by the evaluation map
of `Z`, precomposed with `w` and followed by the dual of `b`. -/
theorem isDerivedCochainDualEvaluation_restrict [(modulePullback R' S' f').Additive]
    (X X₀ : CochainComplex (SheafOfModules.{w} (ringCatSheaf R')) ℤ)
    (Z Z₀ : CochainComplex (SheafOfModules.{w} (ringCatSheaf S')) ℤ)
    (γ : X₀ ⟶ (sheafCochainDual R').obj (op X)) (γ' : Z₀ ⟶ (sheafCochainDual S').obj (op Z))
    (w : ((modulePullback R' S' f').mapHomologicalComplex (ComplexShape.up ℤ)).obj X₀ ⟶ Z₀)
    (q : ((modulePullback R' S' f').mapHomologicalComplex (ComplexShape.up ℤ)).obj X ⟶ Z)
    (hγ : ((modulePullback R' S' f').mapHomologicalComplex (ComplexShape.up ℤ)).map γ ≫
        pullbackCochainDualComparison R' S' f' X = w ≫ γ' ≫ (sheafCochainDual S').map q.op)
    {Y : DerivedCategory (SheafOfModules.{w} (ringCatSheaf R'))}
    {Y' : DerivedCategory (SheafOfModules.{w} (ringCatSheaf S'))}
    (y : Y ⟶ DerivedCategory.Q.obj X) (y' : Y' ⟶ DerivedCategory.Q.obj Z)
    (b : (ringedToposTotalLeftPullback R' S' f').obj Y ⟶ Y')
    (hb : (ringedToposTotalLeftPullback R' S' f').map y ≫
        (ringedToposPullbackCochainComparison R' S' f').app X ≫ DerivedCategory.Q.map q = b ≫ y') :
    letI := derived_monoidal_structure R'
    letI := derived_monoidal_structure S'
    letI := (derivedSheafMonoidalClosed R').some
    letI := (derivedSheafMonoidalClosed S').some
    letI : (ringedToposTotalLeftPullback R' S' f').Monoidal :=
      (pullback_symmetric_monoidal R' S' f').toMonoidal
    let QR' := DerivedCategory.Q (C := SheafOfModules.{w} (ringCatSheaf R'))
    let QS' := DerivedCategory.Q (C := SheafOfModules.{w} (ringCatSheaf S'))
    let L := ringedToposTotalLeftPullback R' S' f'
    ∀ (e₁ : QR'.obj ((sheafCochainDual R').obj (op X)) ⟶ (ihom (QR'.obj X)).obj (𝟙_ _))
      (_ : isDerivedCochainDualEvaluation R' X e₁)
      (e₂ : QS'.obj ((sheafCochainDual S').obj (op Z)) ⟶ (ihom (QS'.obj Z)).obj (𝟙_ _))
      (_ : isDerivedCochainDualEvaluation S' Z e₂),
      L.map (QR'.map γ ≫ e₁ ≫ (pre y).app (𝟙_ _)) ≫ monoidalInternalDualComparison L Y =
        (ringedToposPullbackCochainComparison R' S' f').app X₀ ≫ QS'.map w ≫
          (QS'.map γ' ≫ e₂ ≫ (pre y').app (𝟙_ _)) ≫ (pre b).app (𝟙_ _) := by
  intro QR' QS' L e₁ he₁ e₂ he₂
  let _ := derived_monoidal_structure R'
  let _ := derived_monoidal_structure S'
  let _ := (derivedSheafMonoidalClosed R').some
  let _ := (derivedSheafMonoidalClosed S').some
  let _ : L.Monoidal := (pullback_symmetric_monoidal R' S' f').toMonoidal
  obtain ⟨e₁', he₁'⟩ := exists_isDerivedCochainDualEvaluation S'
    (((modulePullback R' S' f').mapHomologicalComplex (ComplexShape.up ℤ)).obj X)
  exact map_evaluation_square L ((ringedToposPullbackCochainComparison R' S' f').naturality γ)
    (isDerivedCochainDualEvaluation_pullback R' S' f' X e₁ he₁ e₁' he₁')
    (map_square_comp QS' hγ)
    (isDerivedCochainDualEvaluation_naturality S' q e₂ he₂ e₁' he₁') hb

end HodgeAtoms.Stack
