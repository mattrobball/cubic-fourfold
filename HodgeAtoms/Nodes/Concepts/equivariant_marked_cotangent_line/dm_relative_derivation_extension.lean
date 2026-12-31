module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_relative_differential_on_sections
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.dm_relative_derivation_local
import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.dm_relative_derivation_descent_tools
import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.dm_relative_derivation_charts
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_objects_cover
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.structure_sheaf.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.source_site_binary_products
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_ring_map_mem_range
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_ring_map_toSheafify_app
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.sectionwise_value.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.geometric_morphism.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_presheaf_restriction.api
import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.inverse_image_sections_locally_pulled_back
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.etale_differentials_slice_derivations
import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_comparison_exists.presheaf_realization_derivation

public noncomputable section

open CategoryTheory Opposite TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Stack

namespace HodgeAtoms

universe u

/-- A derivation on an affine object of the small étale site extends to every affine object over
it. -/
private theorem dmDerivation_extension {S : StackInGroupoids.{u}} (hS : IsDeligneMumford S)
    {Z T : AlgebraicSpaceEtaleObject S.toSchPseudofunctor} (hZ : IsAffineEtaleObject Z)
    (hT : IsAffineEtaleObject T) (k : T ⟶ Z)
    (N : PresheafOfModulesOfCommRing (structureSheafCommRing S.toSchPseudofunctor).obj)
    (δ : (structureSheafCommRing S.toSchPseudofunctor).obj.obj (op Z) →+ N.obj (op Z))
    (hmul : ∀ s t, δ (s * t) = s • δ t + t • δ s) :
    ∃ δ' : (structureSheafCommRing S.toSchPseudofunctor).obj.obj (op T) →+ N.obj (op T),
      (∀ s t, δ' (s * t) = s • δ' t + t • δ' s) ∧
      ∀ s, δ' ((structureSheafCommRing S.toSchPseudofunctor).obj.map k.op s) =
        N.map k.op (δ s) := by
  let D : Derivation ℤ ((structureSheafCommRing S.toSchPseudofunctor).obj.obj (op Z))
      (N.obj (op Z)) := Derivation.mk' δ.toIntLinearMap hmul
  obtain ⟨E, hE⟩ := derivation_exists_extension_of_etale
    ((structureSheafCommRing S.toSchPseudofunctor).obj.map k.op).hom
    (EtaleDiffLF.structureSheafCommRing_map_etale S hS hZ hT k)
    (AddMonoidHom.mk' (fun m : N.obj (op Z) => (N.map k.op m : N.obj (op T)))
      fun a b => map_add _ a b)
    (fun a m => N.map_smul k.op a m) D
  exact ⟨E.toLinearMap.toAddMonoidHom, fun s t => E.leibniz s t, hE⟩

/-- Sections of a sheaf of modules on the small étale site are detected on the affine members of a
covering sieve. -/
private theorem dmModule_eq_of_affine_cover {S : StackInGroupoids.{u}}
    (N : SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing S.toSchPseudofunctor)))
    {Z : AlgebraicSpaceEtaleObject S.toSchPseudofunctor} (R : Sieve Z)
    (hR : R ∈ etaleTopology S.toSchPseudofunctor Z) (x y : N.val.obj (op Z))
    (h : ∀ ⦃T : AlgebraicSpaceEtaleObject S.toSchPseudofunctor⦄ (k : T ⟶ Z), R k →
      IsAffineEtaleObject T → N.val.map k.op x = N.val.map k.op y) : x = y := by
  let R' : Sieve Z := Sieve.generate fun T k => R k ∧ IsAffineEtaleObject T
  have hR' : R' ∈ etaleTopology S.toSchPseudofunctor Z := by
    refine (etaleTopology S.toSchPseudofunctor).transitive hR R' fun T k hk => ?_
    refine (etaleTopology S.toSchPseudofunctor).superset_covering ?_
      (affineEtale_coversByProperty S.toSchPseudofunctor T)
    rintro T' m ⟨T₀, m₁, m₀, hT₀, rfl⟩
    exact ⟨T₀, m₁, m₀ ≫ k, ⟨R.downward_closed hk m₀, hT₀⟩, (Category.assoc _ _ _).symm⟩
  have hsep := ((isSheaf_iff_isSheaf_of_type _ _).1
    ((Presheaf.isSheaf_iff_isSheaf_forget (etaleTopology S.toSchPseudofunctor) _
      (forget AddCommGrpCat.{u + 1})).1 N.isSheaf) R' hR').isSeparatedFor
  refine hsep.ext fun T m hm => ?_
  obtain ⟨T₀, m₁, k, ⟨hk, hT₀⟩, rfl⟩ := hm
  change N.val.presheaf.map (m₁ ≫ k).op x = N.val.presheaf.map (m₁ ≫ k).op y
  rw [op_comp, Functor.map_comp]
  exact congrArg (N.val.presheaf.map m₁.op) (h k hk hT₀)

/-- Restriction of a global function, viewed in the structure sheaf. -/
private theorem dmStructure_restrict {S : StackInGroupoids.{u}}
    {Z T : AlgebraicSpaceEtaleObject S.toSchPseudofunctor} (k : T ⟶ Z)
    (s : globalFunctions Z.V.obj) :
    (structureSheafCommRing S.toSchPseudofunctor).obj.map k.op
        (((toSheafify (etaleTopology S.toSchPseudofunctor)
          (structurePresheaf S.toSchPseudofunctor)).app (op Z)).hom s) =
      ((toSheafify (etaleTopology S.toSchPseudofunctor)
        (structurePresheaf S.toSchPseudofunctor)).app (op T)).hom
          (globalFunctionsMap (EtaleSiteHom.φ k).hom s) := by
  refine (NatTrans.naturality_apply
    (toSheafify (etaleTopology S.toSchPseudofunctor)
      (structurePresheaf S.toSchPseudofunctor)) k.op s).symm.trans ?_
  exact congrArg _ (DFunLike.congr_fun
    (structurePresheaf_map_hom S.toSchPseudofunctor @AlgebraicGeometry.Etale k.op) s)

variable {X Y X' Y' : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (hX' : IsDeligneMumford X') (hY' : IsDeligneMumford Y')
    {p : StackInGroupoids.Hom Y X} {p' : StackInGroupoids.Hom Y' X'}
    {f : StackInGroupoids.Hom X' X} {g : StackInGroupoids.Hom Y' Y}
    (cart : IsTwoCartesian g p' p f)

set_option quotPrecheck false in
local notation "𝔐" =>
  (show PresheafOfModulesOfCommRing (structureSheafCommRing Y'.toSchPseudofunctor).obj from
    ((dmModulePullback g hY hY').obj
      (sheafDifferentialPair (inducedEtaleRingedToposMorphism p hX hY).structureMap).1).val)

/-- The chart data of an object of the fibre product: a point of an affine chart of `Y` which lies
over an affine chart of `X`, and a section pair at an affine chart of `X'`. -/
private def DmSquareChart (p : StackInGroupoids.Hom Y X) (p' : StackInGroupoids.Hom Y' X')
    (g : StackInGroupoids.Hom Y' Y) (T : AlgebraicSpaceEtaleObject Y'.toSchPseudofunctor) : Prop :=
  (∃ V : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor, IsAffineEtaleObject V ∧
    ∃ _ : ((inducedEtaleRingedToposMorphism g hY hY').geometric.L.obj
        ((presheafToSheaf (etaleTopology Y.toSchPseudofunctor) (Type (u + 1))).obj
          (yoneda.obj V))).obj.obj (op T),
    ∃ R : AlgebraicSpaceEtaleObject X.toSchPseudofunctor, IsAffineEtaleObject R ∧
      Nonempty (((sectionPairFunctor p hX hY).obj R).obj.obj (op V))) ∧
  ∃ E : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor, IsAffineEtaleObject E ∧
    Nonempty (((sectionPairFunctor p' hX' hY').obj E).obj.obj (op T))

/-- Every object of the fibre product is covered by affine objects carrying chart data. -/
private theorem dmSquareChart_cover (W : AlgebraicSpaceEtaleObject Y'.toSchPseudofunctor) :
    Sieve.generate (fun T (_ : T ⟶ W) =>
        IsAffineEtaleObject T ∧ DmSquareChart hX hY hX' hY' p p' g T) ∈
      etaleTopology Y'.toSchPseudofunctor W := by
  let J := etaleTopology Y'.toSchPseudofunctor
  let S : Sieve W :=
    { arrows := fun T _ => DmSquareChart hX hY hX' hY' p p' g T
      downward_closed := by
        rintro T T' k ⟨⟨V, hV, a, R, hR, hsp⟩, E, hE, ⟨sq⟩⟩ m
        exact ⟨⟨V, hV, ((inducedEtaleRingedToposMorphism g hY hY').geometric.L.obj
            ((presheafToSheaf (etaleTopology Y.toSchPseudofunctor) (Type (u + 1))).obj
              (yoneda.obj V))).obj.map m.op a, R, hR, hsp⟩,
          E, hE, ⟨((sectionPairFunctor p' hX' hY').obj E).obj.map m.op sq⟩⟩ }
  have hS : S ∈ J W := by
    obtain ⟨S₁, hS₁, h₁⟩ := dmEtale_affineTargetChart_sieve g hY hY' W
    obtain ⟨S₂, hS₂, h₂⟩ := dmEtale_affineTargetChart_sieve p' hX' hY' W
    refine J.transitive (J.intersection_covering hS₁ hS₂) S fun T k hk => ?_
    obtain ⟨B, hB, v, hv, ⟨sp⟩⟩ := h₁ k hk.1
    obtain ⟨E, hE, c, hc, ⟨sq⟩⟩ := h₂ k hk.2
    obtain ⟨ι, _, _⟩ := exists_sheafifiedRepresentableIso_inducedEtale g hY hY'
    let V₀ : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor := ⟨AlgSpace.ofScheme.obj B, v, hv⟩
    let a := (ι.inv.app V₀).hom.app (op T) sp
    obtain ⟨S₃, hS₃, h₃⟩ := dmEtale_affineTargetChart_sieve p hX hY V₀
    obtain ⟨R, hR, h₄⟩ := dmPoint_lift_affine g hY hY' V₀ S₃ hS₃ T a
    refine J.superset_covering (fun T' m hm => ?_) hR
    obtain ⟨V, n, hV, hn, a', _⟩ := h₄ m hm
    obtain ⟨C, hC, c₀, hc₀, ⟨spR⟩⟩ := h₃ n hn
    let E₀ : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor := ⟨AlgSpace.ofScheme.obj E, c, hc⟩
    exact ⟨⟨V, hV, a', ⟨AlgSpace.ofScheme.obj C, c₀, hc₀⟩,
        (isAffineEtaleObject_iff _).2 ⟨C, hC, ⟨Iso.refl _⟩⟩, ⟨spR⟩⟩,
      E₀, (isAffineEtaleObject_iff _).2 ⟨E, hE, ⟨Iso.refl _⟩⟩,
      ⟨((sectionPairFunctor p' hX' hY').obj E₀).obj.map m.op sq⟩⟩
  refine J.transitive hS _ fun T k hk => ?_
  refine J.superset_covering ?_ (affineEtale_coversByProperty Y'.toSchPseudofunctor T)
  rintro T' m ⟨T₀, m₁, m₀, hT₀, rfl⟩
  exact ⟨T₀, m₁, m₀ ≫ k, ⟨hT₀, S.downward_closed hk m₀⟩, (Category.assoc _ _ _).symm⟩

include cart in
/-- On an affine object carrying chart data there is a derivation all of whose affine étale
extensions send `a^* b` to `a^*(d b)` for every point `a` of every chart of `Y`, and kill the
functions pulled back from `X'`. -/
private theorem dmSquareChart_universal (Z : AlgebraicSpaceEtaleObject Y'.toSchPseudofunctor)
    (hZ : IsAffineEtaleObject Z) (hc : DmSquareChart hX hY hX' hY' p p' g Z) :
    ∃ δ : (structureSheafCommRing Y'.toSchPseudofunctor).obj.obj (op Z) →+ (𝔐).obj (op Z),
      (∀ s t, δ (s * t) = s • δ t + t • δ s) ∧
      ∀ (T : AlgebraicSpaceEtaleObject Y'.toSchPseudofunctor), IsAffineEtaleObject T →
        ∀ (k : T ⟶ Z)
          (δ' : (structureSheafCommRing Y'.toSchPseudofunctor).obj.obj (op T) →+ (𝔐).obj (op T)),
        (∀ s t, δ' (s * t) = s • δ' t + t • δ' s) →
        (∀ s, δ' ((structureSheafCommRing Y'.toSchPseudofunctor).obj.map k.op s) =
          (𝔐).map k.op (δ s)) →
        (∀ (V : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
          (a : ((inducedEtaleRingedToposMorphism g hY hY').geometric.L.obj
            ((presheafToSheaf (etaleTopology Y.toSchPseudofunctor) (Type (u + 1))).obj
              (yoneda.obj V))).obj.obj (op T))
          (b : (structureSheafCommRing Y.toSchPseudofunctor).obj.obj (op V)),
          δ' (cotangentPulledBackRingSections
              (inducedEtaleRingedToposMorphism g hY hY').geometric
              (inducedEtaleRingedToposMorphism g hY hY').structureMap a b) =
            dmPulledDifferential hX hY hY' p g V T a b) ∧
        ∀ r, δ' ((inducedEtaleRingedToposMorphism p' hX' hY').structureMap.hom.app (op T) r) =
          0 := by
  obtain ⟨⟨V, hV, a, R, hR, ⟨spR⟩⟩, E, hE, ⟨sq⟩⟩ := hc
  obtain ⟨δ, hmul, hδV, hδE⟩ :=
    dmSquareDerivation_exists hX hY hX' hY' cart Z hZ V hV a R hR spR
  refine ⟨δ, hmul, fun T hT k δ' hmul' hext => ?_⟩
  -- every chart over the given one computes the extensions of `δ'`
  have key : ∀ (U : AlgebraicSpaceEtaleObject Y'.toSchPseudofunctor) (hU : IsAffineEtaleObject U)
      (m : U ⟶ T)
      (δ'' : (structureSheafCommRing Y'.toSchPseudofunctor).obj.obj (op U) →+ (𝔐).obj (op U)),
      (∀ s t, δ'' (s * t) = s • δ'' t + t • δ'' s) →
      (∀ s, δ'' ((structureSheafCommRing Y'.toSchPseudofunctor).obj.map m.op s) =
        (𝔐).map m.op (δ' s)) →
      ∀ (W : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) (hW : IsAffineEtaleObject W)
        (u : W ⟶ V)
        (a' : ((inducedEtaleRingedToposMorphism g hY hY').geometric.L.obj
          ((presheafToSheaf (etaleTopology Y.toSchPseudofunctor) (Type (u + 1))).obj
            (yoneda.obj W))).obj.obj (op U)),
        ((inducedEtaleRingedToposMorphism g hY hY').geometric.L.map
          ((presheafToSheaf (etaleTopology Y.toSchPseudofunctor) (Type (u + 1))).map
            (yoneda.map u))).hom.app (op U) a' =
          ((inducedEtaleRingedToposMorphism g hY hY').geometric.L.obj
            ((presheafToSheaf (etaleTopology Y.toSchPseudofunctor) (Type (u + 1))).obj
              (yoneda.obj V))).obj.map (m ≫ k).op a →
        ∃ D : (structureSheafCommRing Y'.toSchPseudofunctor).obj.obj (op U) →+ (𝔐).obj (op U),
          δ'' = D ∧
          (∀ b : (structureSheafCommRing Y.toSchPseudofunctor).obj.obj (op W),
            D (cotangentPulledBackRingSections
              (inducedEtaleRingedToposMorphism g hY hY').geometric
              (inducedEtaleRingedToposMorphism g hY hY').structureMap a' b) =
            dmPulledDifferential hX hY hY' p g W U a' b) ∧
          ∀ (E' : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor), IsAffineEtaleObject E' →
            ∀ (sq' : ((sectionPairFunctor p' hX' hY').obj E').obj.obj (op U))
              (e : globalFunctions E'.V.obj),
              D (((toSheafify (etaleTopology Y'.toSchPseudofunctor)
                (structurePresheaf Y'.toSchPseudofunctor)).app (op U)).hom
                  (globalFunctionsMap sq'.1.hom e)) = 0 := by
    intro U hU m δ'' hmul'' hext'' W hW u a' ha'
    obtain ⟨D, hD, hDV, hDE⟩ := dmSquareDerivation_exists hX hY hX' hY' cart U hU W hW a' R hR
      (((sectionPairFunctor p hX hY).obj R).obj.map u.op spR)
    have htwice : ∀ s, δ'' ((structureSheafCommRing Y'.toSchPseudofunctor).obj.map
        (m ≫ k).op s) = (𝔐).map m.op ((𝔐).map k.op (δ s)) := by
      intro s
      have hs : (structureSheafCommRing Y'.toSchPseudofunctor).obj.map (m ≫ k).op s =
          (structureSheafCommRing Y'.toSchPseudofunctor).obj.map m.op
            ((structureSheafCommRing Y'.toSchPseudofunctor).obj.map k.op s) := by
        rw [op_comp, Functor.map_comp, ConcreteCategory.comp_apply]
      rw [hs, hext'', hext]
    have hzero : δ'' - D = 0 := by
      refine dmSquareDerivation_eq_zero hX hY hX' hY' cart U hU V hV
        (((inducedEtaleRingedToposMorphism g hY hY').geometric.L.obj
          ((presheafToSheaf (etaleTopology Y.toSchPseudofunctor) (Type (u + 1))).obj
            (yoneda.obj V))).obj.map (m ≫ k).op a) E hE
        (((sectionPairFunctor p' hX' hY').obj E).obj.map (m ≫ k).op sq) (δ'' - D)
        (fun s t => ?_) (fun b => ?_) (fun e => ?_)
      · rw [AddMonoidHom.sub_apply, AddMonoidHom.sub_apply, AddMonoidHom.sub_apply, hmul'',
          hD, smul_sub, smul_sub]
        abel
      · rw [AddMonoidHom.sub_apply, sub_eq_zero]
        have h₁ : δ'' (cotangentPulledBackRingSections
            (inducedEtaleRingedToposMorphism g hY hY').geometric
            (inducedEtaleRingedToposMorphism g hY hY').structureMap
            (((inducedEtaleRingedToposMorphism g hY hY').geometric.L.obj
              ((presheafToSheaf (etaleTopology Y.toSchPseudofunctor) (Type (u + 1))).obj
                (yoneda.obj V))).obj.map (m ≫ k).op a) b) =
            dmPulledDifferential hX hY hY' p g V U
              (((inducedEtaleRingedToposMorphism g hY hY').geometric.L.obj
                ((presheafToSheaf (etaleTopology Y.toSchPseudofunctor) (Type (u + 1))).obj
                  (yoneda.obj V))).obj.map (m ≫ k).op a) b := by
          refine (congrArg δ'' (dmPulledRing_restrict
            (inducedEtaleRingedToposMorphism g hY hY').geometric
            (inducedEtaleRingedToposMorphism g hY hY').structureMap (m ≫ k) a b).symm).trans ?_
          refine (htwice _).trans ?_
          refine (congrArg (fun y => (𝔐).map m.op ((𝔐).map k.op y)) (hδV b)).trans ?_
          refine (congrArg ((𝔐).map m.op)
            (dmPulledDifferential_restrict hX hY hY' p g V k a b)).trans ?_
          refine (dmPulledDifferential_restrict hX hY hY' p g V m _ b).trans ?_
          exact congrArg (fun x => dmPulledDifferential hX hY hY' p g V U x b)
            (by rw [op_comp, Functor.map_comp]; rfl)
        refine h₁.trans ?_
        rw [← ha', dmPulledDifferential_map]
        exact (hDV _).symm.trans (congrArg D (dmPulledRing_map
          (inducedEtaleRingedToposMorphism g hY hY').geometric
          (inducedEtaleRingedToposMorphism g hY hY').structureMap u a' b).symm)
      · refine sub_eq_zero.2 (Eq.trans ?_ (hDE E hE _ e).symm)
        have hsq : globalFunctionsMap
              (((sectionPairFunctor p' hX' hY').obj E).obj.map (m ≫ k).op sq).1.hom e =
            globalFunctionsMap (EtaleSiteHom.φ (m ≫ k)).hom (globalFunctionsMap sq.1.hom e) := by
          rw [globalFunctionsMap_comp_apply]
          have h : (((sectionPairFunctor p' hX' hY').obj E).obj.map (m ≫ k).op sq).1 =
              EtaleSiteHom.φ (m ≫ k) ≫ sq.1 :=
            sectionPairPresheaf_map_fst p' hX' hY' E (m ≫ k) sq
          rw [h]
          rfl
        rw [hsq, ← dmStructure_restrict]
        refine (htwice _).trans ?_
        rw [hδE E hE sq e]
        exact (congrArg _ (map_zero _)).trans (map_zero _)
    exact ⟨D, sub_eq_zero.1 hzero, hDV, hDE⟩
  refine ⟨fun V' a' b => ?_, fun r => ?_⟩
  · have : Limits.HasBinaryProducts (AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) :=
      etaleSite_hasBinaryProducts Y hY
    obtain ⟨q, hq₁, hq₂⟩ := inverseImage_representable_prod
      (inducedEtaleRingedToposMorphism g hY hY').geometric V V'
      (((inducedEtaleRingedToposMorphism g hY hY').geometric.L.obj
        ((presheafToSheaf (etaleTopology Y.toSchPseudofunctor) (Type (u + 1))).obj
          (yoneda.obj V))).obj.map k.op a) a'
    obtain ⟨R₁, hR₁, h₁⟩ := dmPoint_lift_affine g hY hY' (V ⨯ V') ⊤
      ((etaleTopology Y.toSchPseudofunctor).top_mem _) T q
    refine dmModule_eq_of_affine_cover ((dmModulePullback g hY hY').obj
      (sheafDifferentialPair (inducedEtaleRingedToposMorphism p hX hY).structureMap).1)
      R₁ hR₁ _ _ fun U m hm hU => ?_
    obtain ⟨W, n, hW, -, a'', ha''⟩ := h₁ m hm
    have hfst : ((inducedEtaleRingedToposMorphism g hY hY').geometric.L.map
        ((presheafToSheaf (etaleTopology Y.toSchPseudofunctor) (Type (u + 1))).map
          (yoneda.map (n ≫ Limits.prod.fst)))).hom.app (op U) a'' =
        ((inducedEtaleRingedToposMorphism g hY hY').geometric.L.obj
          ((presheafToSheaf (etaleTopology Y.toSchPseudofunctor) (Type (u + 1))).obj
            (yoneda.obj V))).obj.map (m ≫ k).op a := by
      rw [Functor.map_comp, Functor.map_comp, Functor.map_comp]
      change ((inducedEtaleRingedToposMorphism g hY hY').geometric.L.map
        ((presheafToSheaf (etaleTopology Y.toSchPseudofunctor) (Type (u + 1))).map
          (yoneda.map Limits.prod.fst))).hom.app (op U)
        (((inducedEtaleRingedToposMorphism g hY hY').geometric.L.map
          ((presheafToSheaf (etaleTopology Y.toSchPseudofunctor) (Type (u + 1))).map
            (yoneda.map n))).hom.app (op U) a'') = _
      rw [ha'', NatTrans.naturality_apply, hq₁, op_comp, Functor.map_comp,
        ConcreteCategory.comp_apply]
    have hsnd : ((inducedEtaleRingedToposMorphism g hY hY').geometric.L.map
        ((presheafToSheaf (etaleTopology Y.toSchPseudofunctor) (Type (u + 1))).map
          (yoneda.map (n ≫ Limits.prod.snd)))).hom.app (op U) a'' =
        ((inducedEtaleRingedToposMorphism g hY hY').geometric.L.obj
          ((presheafToSheaf (etaleTopology Y.toSchPseudofunctor) (Type (u + 1))).obj
            (yoneda.obj V'))).obj.map m.op a' := by
      rw [Functor.map_comp, Functor.map_comp, Functor.map_comp]
      change ((inducedEtaleRingedToposMorphism g hY hY').geometric.L.map
        ((presheafToSheaf (etaleTopology Y.toSchPseudofunctor) (Type (u + 1))).map
          (yoneda.map Limits.prod.snd))).hom.app (op U)
        (((inducedEtaleRingedToposMorphism g hY hY').geometric.L.map
          ((presheafToSheaf (etaleTopology Y.toSchPseudofunctor) (Type (u + 1))).map
            (yoneda.map n))).hom.app (op U) a'') = _
      rw [ha'', NatTrans.naturality_apply, hq₂]
    obtain ⟨δ'', hmul'', hext''⟩ :=
      dmDerivation_extension hY' hT hU m 𝔐 δ' hmul'
    obtain ⟨D, hD, hDV, -⟩ := key U hU m δ'' hmul'' hext'' W hW (n ≫ Limits.prod.fst) a'' hfst
    refine (hext'' _).symm.trans ?_
    refine Eq.trans ?_ (dmPulledDifferential_restrict hX hY hY' p g V' m a' b).symm
    refine (congrArg δ'' (dmPulledRing_restrict
      (inducedEtaleRingedToposMorphism g hY hY').geometric
      (inducedEtaleRingedToposMorphism g hY hY').structureMap m a' b)).trans ?_
    rw [hD, ← hsnd, dmPulledDifferential_map]
    exact (congrArg D (dmPulledRing_map
      (inducedEtaleRingedToposMorphism g hY hY').geometric
      (inducedEtaleRingedToposMorphism g hY hY').structureMap (n ≫ Limits.prod.snd) a'' b)).trans
        (hDV _)
  · obtain ⟨R₂, hR₂, h₂⟩ := (ringedInverseImage_sections_locally_pulledBack
      (inducedEtaleRingedToposMorphism p' hX' hY').geometric
      (structureSheafCommRing X'.toSchPseudofunctor)).1 T r
    refine dmModule_eq_of_affine_cover ((dmModulePullback g hY hY').obj
      (sheafDifferentialPair (inducedEtaleRingedToposMorphism p hX hY).structureMap).1)
      R₂ hR₂ _ _ fun U m hm hU => ?_
    obtain ⟨V₂, q, x, hx⟩ := h₂ m hm
    obtain ⟨R₃, hR₃, h₃⟩ := dmPoint_lift_affine p' hX' hY' V₂ ⊤
      ((etaleTopology X'.toSchPseudofunctor).top_mem _) U q
    refine dmModule_eq_of_affine_cover ((dmModulePullback g hY hY').obj
      (sheafDifferentialPair (inducedEtaleRingedToposMorphism p hX hY).structureMap).1)
      R₃ hR₃ _ _ fun U' m₂ hm₂ hU' => ?_
    obtain ⟨E₁, n, hE₁, -, q₁, hq₁⟩ := h₃ m₂ hm₂
    obtain ⟨δ'', hmul'', hext''⟩ :=
      dmDerivation_extension hY' hT hU' (m₂ ≫ m) 𝔐 δ' hmul'
    obtain ⟨D, hD, -, hDE⟩ := key U' hU' (m₂ ≫ m) δ'' hmul'' hext'' V hV (𝟙 V)
      (((inducedEtaleRingedToposMorphism g hY hY').geometric.L.obj
        ((presheafToSheaf (etaleTopology Y.toSchPseudofunctor) (Type (u + 1))).obj
          (yoneda.obj V))).obj.map ((m₂ ≫ m) ≫ k).op a) (by
        rw [yoneda.map_id, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
        rfl)
    have htwice : (𝔐).map m₂.op ((𝔐).map m.op
          (δ' ((inducedEtaleRingedToposMorphism p' hX' hY').structureMap.hom.app (op T) r))) =
        δ'' ((structureSheafCommRing Y'.toSchPseudofunctor).obj.map (m₂ ≫ m).op
          ((inducedEtaleRingedToposMorphism p' hX' hY').structureMap.hom.app (op T) r)) := by
      rw [hext'', op_comp]
      exact (ConcreteCategory.congr_hom (((dmModulePullback g hY hY').obj
        (sheafDifferentialPair
          (inducedEtaleRingedToposMorphism p hX hY).structureMap).1).val.presheaf.map_comp
            m.op m₂.op) _).symm
    obtain ⟨s, hs⟩ : ∃ s : globalFunctions E₁.V.obj,
        ((toSheafify (etaleTopology X'.toSchPseudofunctor)
          (structurePresheaf X'.toSchPseudofunctor)).app (op E₁)).hom s =
        (structureSheafCommRing X'.toSchPseudofunctor).obj.map n.op x := by
      have := isIso_toSheafify_structurePresheaf X'
      exact (ConcreteCategory.bijective_of_isIso
        ((toSheafify (etaleTopology X'.toSchPseudofunctor)
          (structurePresheaf X'.toSchPseudofunctor)).app (op E₁))).2 _
    obtain ⟨sq₁, hsq₁⟩ := dmPulledRing_sectionPair p' hX' hY' E₁ U' q₁
    have hfun : (structureSheafCommRing Y'.toSchPseudofunctor).obj.map (m₂ ≫ m).op
          ((inducedEtaleRingedToposMorphism p' hX' hY').structureMap.hom.app (op T) r) =
        ((toSheafify (etaleTopology Y'.toSchPseudofunctor)
          (structurePresheaf Y'.toSchPseudofunctor)).app (op U')).hom
            (globalFunctionsMap sq₁.1.hom s) := by
      have e : cotangentPulledBackRingSections
            (inducedEtaleRingedToposMorphism p' hX' hY').geometric (𝟙 _) q₁
            ((structureSheafCommRing X'.toSchPseudofunctor).obj.map n.op x) =
          ((Sheaf.ringedInverseImage
            (inducedEtaleRingedToposMorphism p' hX' hY').geometric).obj
              (structureSheafCommRing X'.toSchPseudofunctor)).obj.map (m₂ ≫ m).op r := by
        refine (dmPulledRing_map _ _ n q₁ x).symm.trans ?_
        refine (congrArg (fun z => cotangentPulledBackRingSections
          (inducedEtaleRingedToposMorphism p' hX' hY').geometric (𝟙 _) z x) hq₁).trans ?_
        refine (dmPulledRing_restrict _ _ m₂ q x).symm.trans ?_
        rw [hx, op_comp, Functor.map_comp, ConcreteCategory.comp_apply]
      rw [← hsq₁ s, hs, (ringedInverseImage_sections_locally_pulledBack
        (inducedEtaleRingedToposMorphism p' hX' hY').geometric
        (structureSheafCommRing X'.toSchPseudofunctor)).2, e]
      exact (NatTrans.naturality_apply
        (inducedEtaleRingedToposMorphism p' hX' hY').structureMap.hom (m₂ ≫ m).op r).symm
    refine htwice.trans ?_
    rw [hD, hfun]
    refine (hDE E₁ hE₁ sq₁ s).trans ?_
    exact ((congrArg _ (map_zero _)).trans (map_zero _)).symm

/-- In a 2-cartesian square, the pulled-back universal derivation extends to a
`p'`-relative derivation of the structure sheaf of `Y'` with values in `g^* Ω_{Y/X}`. -/
@[blueprint "dm_relative_derivation_extension"]
theorem dmRelativeDerivationExtension {X Y X' Y' : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (hX' : IsDeligneMumford X') (hY' : IsDeligneMumford Y')
    (p : StackInGroupoids.Hom Y X) (p' : StackInGroupoids.Hom Y' X')
    (f : StackInGroupoids.Hom X' X) (g : StackInGroupoids.Hom Y' Y)
    (_cart : IsTwoCartesian g p' p f) :
    ∃ D : PresheafOfModulesOfCommRing.Derivation'
        ((dmModulePullback g hY hY').obj
          (sheafDifferentialPair
            (inducedEtaleRingedToposMorphism p hX hY).structureMap).1).val
        (inducedEtaleRingedToposMorphism p' hX' hY').structureMap.hom,
      ∀ (V : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
        (U : AlgebraicSpaceEtaleObject Y'.toSchPseudofunctor)
        (a : ((inducedEtaleRingedToposMorphism g hY hY').geometric.L.obj
          ((presheafToSheaf (etaleTopology Y.toSchPseudofunctor) (Type (u + 1))).obj
            (yoneda.obj V))).obj.obj (op U))
        (b : (structureSheafCommRing Y.toSchPseudofunctor).obj.obj (op V)),
        D.d (cotangentPulledBackRingSections
            (inducedEtaleRingedToposMorphism g hY hY').geometric
            (inducedEtaleRingedToposMorphism g hY hY').structureMap a b) =
          evaluateDirectImageSection
            (F := (SheafOfModules.toSheaf _ ⋙
              sheafCompose (etaleTopology Y'.toSchPseudofunctor)
                (forget AddCommGrpCat.{u + 1})).obj
              ((dmModulePullback g hY hY').obj
                (sheafDifferentialPair
                  (inducedEtaleRingedToposMorphism p hX hY).structureMap).1))
            (inducedEtaleRingedToposMorphism g hY hY').geometric a
            (((dmModulePullbackAdj g hY hY').unit.app
              (sheafDifferentialPair
                (inducedEtaleRingedToposMorphism p hX hY).structureMap).1).val.app
              (op V)
              ((sheafDifferentialPair
                (inducedEtaleRingedToposMorphism p hX hY).structureMap).2.d b)) := by
  let M := (dmModulePullback g hY hY').obj
    (sheafDifferentialPair (inducedEtaleRingedToposMorphism p hX hY).structureMap).1
  let N : PresheafOfModulesOfCommRing (structureSheafCommRing Y'.toSchPseudofunctor).obj := M.val
  let J := etaleTopology Y'.toSchPseudofunctor
  let O := (structureSheafCommRing Y'.toSchPseudofunctor).obj
  let Charted : AlgebraicSpaceEtaleObject Y'.toSchPseudofunctor → Prop := fun T =>
    IsAffineEtaleObject T ∧ DmSquareChart hX hY hX' hY' p p' g T
  -- the universal derivation on each affine chart
  have hex : ∀ Z, Charted Z → _ := fun Z hZ =>
    dmSquareChart_universal hX hY hX' hY' _cart Z hZ.1 hZ.2
  choose δ hmul huniv using hex
  have hid : ∀ Z (hZ : Charted Z),
      (∀ s, δ Z hZ (O.map (𝟙 Z).op s) = N.map (𝟙 Z).op (δ Z hZ s)) := by
    intro Z hZ s
    have h₁ : O.map (𝟙 Z).op s = s := ConcreteCategory.congr_hom (O.map_id (op Z)) s
    exact (congrArg (δ Z hZ) h₁).trans
      (ConcreteCategory.congr_hom (M.val.presheaf.map_id (op Z)) (δ Z hZ s)).symm
  have hgood := fun Z (hZ : Charted Z) => huniv Z hZ Z hZ.1 (𝟙 Z) (δ Z hZ) (hmul Z hZ) (hid Z hZ)
  -- restriction between charts
  have hres : ∀ Z (hZ : Charted Z) T (hT : Charted T) (k : T ⟶ Z) (s),
      δ T hT (O.map k.op s) = N.map k.op (δ Z hZ s) := by
    intro Z hZ T hT k s
    obtain ⟨δ', hmul', hext⟩ := dmDerivation_extension hY' hZ.1 hT.1 k N (δ Z hZ) (hmul Z hZ)
    have h' := huniv Z hZ T hT.1 k δ' hmul' hext
    obtain ⟨⟨V, hV, a, -⟩, E, hE, ⟨sq⟩⟩ := hT.2
    have hzero : δ T hT - δ' = 0 := by
      refine dmSquareDerivation_eq_zero hX hY hX' hY' _cart T hT.1 V hV a E hE sq (δ T hT - δ')
        (fun s t => ?_) (fun b => ?_) (fun e => ?_)
      · rw [AddMonoidHom.sub_apply, AddMonoidHom.sub_apply, AddMonoidHom.sub_apply, hmul,
          hmul', smul_sub, smul_sub]
        abel
      · rw [AddMonoidHom.sub_apply, (hgood T hT).1, h'.1, sub_self]
      · have hα : ((toSheafify (etaleTopology Y'.toSchPseudofunctor)
              (structurePresheaf Y'.toSchPseudofunctor)).app (op T)).hom
              (globalFunctionsMap sq.1.hom e) ∈
            Set.range ((inducedEtaleRingedToposMorphism p' hX' hY').structureMap.hom.app
              (op T)) := by
          obtain ⟨r, hr⟩ := structureSheafRingMap_mem_range_structureMap p' hX' hY' E T
            (((toSheafify (etaleTopology X'.toSchPseudofunctor)
              (structurePresheaf X'.toSchPseudofunctor)).app (op E)).hom e) sq
          have h₁ := congrArg (fun m => m.hom.app (op T) sq)
            (structureSheafRingMap_toSheafify_app p' hX' hY' E e)
          have h₂ := sectionwiseValue_hom_app_apply p' hX' hY' E e (op T) sq
          exact ⟨r, hr.trans (h₁.trans h₂)⟩
        obtain ⟨r, hr⟩ := hα
        exact sub_eq_zero.2 ((congrArg (δ T hT) hr).symm.trans (((hgood T hT).2 r).trans
          ((h'.2 r).symm.trans (congrArg δ' hr))))
    rw [sub_eq_zero.1 hzero]
    exact hext s
  -- sections are detected on charts
  have hsep : ∀ (W : AlgebraicSpaceEtaleObject Y'.toSchPseudofunctor) (x y : N.obj (op W)),
      (∀ T (k : T ⟶ W), Charted T → N.map k.op x = N.map k.op y) → x = y := by
    intro W x y h
    have hsh := ((isSheaf_iff_isSheaf_of_type _ _).1
      ((Presheaf.isSheaf_iff_isSheaf_forget J _ (forget AddCommGrpCat.{u + 1})).1 M.isSheaf)
        _ (dmSquareChart_cover hX hY hX' hY' (p := p) (p' := p') (g := g) W)).isSeparatedFor
    refine hsh.ext fun T m hm => ?_
    obtain ⟨T₀, m₁, k, hT₀, rfl⟩ := hm
    change M.val.presheaf.map (m₁ ≫ k).op x = M.val.presheaf.map (m₁ ≫ k).op y
    rw [op_comp, Functor.map_comp]
    exact congrArg (M.val.presheaf.map m₁.op) (h T₀ k hT₀)
  have hcomp : ∀ {A B C : AlgebraicSpaceEtaleObject Y'.toSchPseudofunctor} (m : A ⟶ B)
      (k : B ⟶ C) (x : N.obj (op C)), N.map (m ≫ k).op x = N.map m.op (N.map k.op x) :=
    fun m k x => ConcreteCategory.congr_hom (M.val.presheaf.map_comp k.op m.op) x
  have hOcomp : ∀ {A B C : AlgebraicSpaceEtaleObject Y'.toSchPseudofunctor} (m : A ⟶ B)
      (k : B ⟶ C) (s : O.obj (op C)), O.map (m ≫ k).op s = O.map m.op (O.map k.op s) := by
    intro A B C m k s
    rw [op_comp, Functor.map_comp, ConcreteCategory.comp_apply]
  -- glue
  have hglue : ∀ (W : AlgebraicSpaceEtaleObject Y'.toSchPseudofunctor) (s : O.obj (op W)),
      ∃ m : N.obj (op W), ∀ T (k : T ⟶ W) (hT : Charted T),
        N.map k.op m = δ T hT (O.map k.op s) := by
    intro W s
    have hsh := (isSheaf_iff_isSheaf_of_type _ _).1
      ((Presheaf.isSheaf_iff_isSheaf_forget J _ (forget AddCommGrpCat.{u + 1})).1 M.isSheaf)
        _ (dmSquareChart_cover hX hY hX' hY' (p := p) (p' := p') (g := g) W)
    rw [← Presieve.isSheafFor_iff_generate] at hsh
    let fam : Presieve.FamilyOfElements (M.val.presheaf ⋙ forget AddCommGrpCat.{u + 1})
        (X := W) (fun T (_ : T ⟶ W) =>
          IsAffineEtaleObject T ∧ DmSquareChart hX hY hX' hY' p p' g T) :=
      fun T k hT => δ T hT (O.map k.op s)
    have hfam : fam.Compatible := by
      intro T₁ T₂ Z m₁ m₂ k₁ k₂ h₁ h₂ hk
      change N.map m₁.op (δ T₁ h₁ (O.map k₁.op s)) = N.map m₂.op (δ T₂ h₂ (O.map k₂.op s))
      refine hsep Z _ _ fun U n hU => ?_
      rw [← hcomp, ← hcomp, ← hres T₁ h₁ U hU (n ≫ m₁), ← hres T₂ h₂ U hU (n ≫ m₂),
        ← hOcomp, ← hOcomp, Category.assoc, Category.assoc, hk]
    obtain ⟨m, hm, -⟩ := hsh fam hfam
    exact ⟨m, fun T k hT => hm k hT⟩
  choose d hd using hglue
  have hadd : ∀ W s t, d W (s + t) = d W s + d W t := by
    intro W s t
    refine hsep W _ _ fun T k hT => ?_
    rw [map_add, hd W _ T k hT, hd W _ T k hT, hd W _ T k hT, map_add, map_add]
    rfl
  have hleib : ∀ W (s t : O.obj (op W)), d W (s * t) = s • d W t + t • d W s := by
    intro W s t
    refine hsep W _ _ fun T k hT => ?_
    rw [map_add, N.map_smul, N.map_smul, hd W _ T k hT, hd W _ T k hT, hd W _ T k hT, map_mul]
    exact hmul T hT _ _
  have hnat : ∀ {W W' : AlgebraicSpaceEtaleObject Y'.toSchPseudofunctor} (m : W' ⟶ W)
      (s : O.obj (op W)), d W' (O.map m.op s) = N.map m.op (d W s) := by
    intro W W' m s
    refine hsep W' _ _ fun T k hT => ?_
    rw [hd W' _ T k hT, ← hcomp, hd W _ T (k ≫ m) hT, hOcomp]
  have happ : ∀ W r, d W ((inducedEtaleRingedToposMorphism p' hX' hY').structureMap.hom.app
      (op W) r) = 0 := by
    intro W r
    refine hsep W _ _ fun T k hT => ?_
    have h := ConcreteCategory.congr_hom
      ((inducedEtaleRingedToposMorphism p' hX' hY').structureMap.hom.naturality k.op) r
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at h
    rw [map_zero, hd W _ T k hT]
    exact (congrArg (δ T hT) h.symm).trans ((hgood T hT).2 _)
  refine ⟨{ d := fun {W} => AddMonoidHom.mk' (d W.unop) (hadd W.unop)
            d_mul := fun {W} s t => hleib W.unop s t
            d_map := fun {W W'} m s => hnat m.unop s
            d_app := fun {W} r => happ W.unop r }, fun V U a b => ?_⟩
  refine Eq.trans ?_ (dmPulledDifferential_def hX hY hY' p g V U a b)
  change d U (cotangentPulledBackRingSections
    (inducedEtaleRingedToposMorphism g hY hY').geometric
    (inducedEtaleRingedToposMorphism g hY hY').structureMap a b) =
      dmPulledDifferential hX hY hY' p g V U a b
  refine hsep U _ _ fun T k hT => ?_
  rw [hd U _ T k hT, dmPulledDifferential_restrict]
  exact (congrArg (δ T hT) (dmPulledRing_restrict
    (inducedEtaleRingedToposMorphism g hY hY').geometric
    (inducedEtaleRingedToposMorphism g hY hY').structureMap k a b)).trans ((hgood T hT).1 _ _ _)

end HodgeAtoms
