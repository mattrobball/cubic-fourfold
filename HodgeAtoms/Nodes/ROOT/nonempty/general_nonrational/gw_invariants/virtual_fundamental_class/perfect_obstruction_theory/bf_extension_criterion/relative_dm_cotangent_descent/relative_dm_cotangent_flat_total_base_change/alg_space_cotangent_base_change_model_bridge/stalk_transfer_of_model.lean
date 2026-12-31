module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_flat_total_base_change.alg_space_cotangent_base_change_model_bridge.cotangent_transfer_complex_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_flat_total_base_change.alg_space_cotangent_base_change_model_bridge.ringed_topos_cotangent_stalk
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_flat_total_base_change.alg_space_cotangent_base_change_model_bridge.cotangent_fundamental_ring_equiv_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_flat_total_base_change.alg_space_cotangent_base_change_model_bridge.epi_homology_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_flat_total_base_change.alg_space_cotangent_base_change_model_bridge.cotangent_transfer_complex_map.api

/-! # The stalk of the cotangent comparison from a model of the four stalk rings

For a commutative square of ringed topoi and a matched pair of points, four rings which are
identified with the stalk rings, compatibly with the ring maps of the square, decide whether the
cotangent comparison is a quasi-isomorphism at the point. No geometry enters. -/

public section

open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe w v

/-- At a matched pair of points of a commutative square of ringed topoi, let `α` and `β` be the
stalk ring maps of the base and of the total spaces. If four rings with maps between them are
identified with the four stalk rings compatibly, then the stalk of the cotangent comparison map of
the square is a quasi-isomorphism if the fundamental composite of cotangent complexes of the four
rings is one, and it is an epimorphism on homology in a degree if that composite is. -/
theorem stalk_transferMap_transport_of_ringModel
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [J.HasSheafCompose (forget RingCat.{w})] [K.HasSheafCompose (forget RingCat.{w})]
    [J.HasSheafCompose (forget AddCommGrpCat.{w})] [K.HasSheafCompose (forget AddCommGrpCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {A B : Sheaf J CommRingCat.{w}} {A' B' : Sheaf K CommRingCat.{w}}
    (φ : A ⟶ B) (φ' : A' ⟶ B') (g : RingedToposMorphism B B')
    (a : (ringedInverseImage g.geometric).obj A ⟶ A')
    (comm : (ringedInverseImage g.geometric).map φ ≫ g.structureMap = a ≫ φ')
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B'))]
    (p : K.Point.{w}) (q : J.Point.{w})
    (e_stalk : q.sheafFiber (A := Type w) ≅ g.geometric.L ⋙ p.sheafFiber (A := Type w))
    (α : (q.presheafFiber (A := CommRingCat.{w})).obj A.obj →+*
      (p.presheafFiber (A := CommRingCat.{w})).obj A'.obj)
    (β : (q.presheafFiber (A := CommRingCat.{w})).obj B.obj →+*
      (p.presheafFiber (A := CommRingCat.{w})).obj B'.obj)
    (hα : ∀ (V : C) (y : q.fiber.obj V) (r : A.obj.obj (op V)),
      α ((q.toPresheafFiber V y A.obj).hom r) =
        (p.presheafFiberCompIso (forget CommRingCat.{w})).hom.app A'.obj
          ((p.sheafFiber (A := Type w)).map
            (g.geometric.adj.counit.app ((sheafCompose K (forget CommRingCat.{w})).obj A'))
            (e_stalk.hom.app (g.geometric.R.obj ((sheafCompose K (forget CommRingCat.{w})).obj A'))
              (q.toPresheafFiber V y
                (g.geometric.R.obj ((sheafCompose K (forget CommRingCat.{w})).obj A')).obj
                (((RingedToposMorphism.ringedInverseDirectAdjunction g.geometric).homEquiv
                  A A' a).hom.app (op V) r)))))
    (hβ : ∀ (V : C) (y : q.fiber.obj V) (r : B.obj.obj (op V)),
      β ((q.toPresheafFiber V y B.obj).hom r) =
        (p.presheafFiberCompIso (forget CommRingCat.{w})).hom.app B'.obj
          ((p.sheafFiber (A := Type w)).map
            (g.geometric.adj.counit.app ((sheafCompose K (forget CommRingCat.{w})).obj B'))
            (e_stalk.hom.app (g.geometric.R.obj ((sheafCompose K (forget CommRingCat.{w})).obj B'))
              (q.toPresheafFiber V y
                (g.geometric.R.obj ((sheafCompose K (forget CommRingCat.{w})).obj B')).obj
                (((RingedToposMorphism.ringedInverseDirectAdjunction g.geometric).homEquiv
                  B B' g.structureMap).hom.app (op V) r)))))
    (hsq : ((p.presheafFiber (A := CommRingCat.{w})).map φ'.hom).hom.comp α =
      β.comp ((q.presheafFiber (A := CommRingCat.{w})).map φ.hom).hom)
    {R₁ A₁ B₁ C₁ : Type v} [CommRing R₁] [CommRing A₁] [CommRing B₁] [CommRing C₁]
    [Algebra R₁ A₁] [Algebra R₁ B₁] [Algebra R₁ C₁] [Algebra A₁ C₁] [Algebra B₁ C₁]
    [IsScalarTower R₁ A₁ C₁] [IsScalarTower R₁ B₁ C₁]
    (ρR : R₁ ≃+* (q.presheafFiber (A := CommRingCat.{w})).obj A.obj)
    (ρA : A₁ ≃+* (p.presheafFiber (A := CommRingCat.{w})).obj A'.obj)
    (ρB : B₁ ≃+* (q.presheafFiber (A := CommRingCat.{w})).obj B.obj)
    (ρC : C₁ ≃+* (p.presheafFiber (A := CommRingCat.{w})).obj B'.obj)
    (hRA : ∀ r, ρA (algebraMap R₁ A₁ r) = α (ρR r))
    (hRB : ∀ r, ρB (algebraMap R₁ B₁ r) =
      ((q.presheafFiber (A := CommRingCat.{w})).map φ.hom).hom (ρR r))
    (hAC : ∀ r, ρC (algebraMap A₁ C₁ r) =
      ((p.presheafFiber (A := CommRingCat.{w})).map φ'.hom).hom (ρA r))
    (hBC : ∀ r, ρC (algebraMap B₁ C₁ r) = β (ρB r)) :
    (QuasiIso
      (Stacks.CommAlgCat.cotangentExtendScalarsComplexMap (A := R₁) (A' := R₁)
          (B := CommAlgCat.of R₁ B₁) (B' := CommAlgCat.of R₁ C₁)
          (IsScalarTower.toAlgHom R₁ B₁ C₁) ≫
        Stacks.CommAlgCat.cotangentComplexBaseRingMap R₁ A₁ C₁) →
      QuasiIso (((Stacks.sheafModuleFiberOfCommRing p B').mapHomologicalComplex
        (ComplexShape.up ℤ)).map (cotangentTransferComplexMap φ φ' g a comm))) ∧
    ∀ i : ℤ, Epi (HomologicalComplex.homologyMap
      (Stacks.CommAlgCat.cotangentExtendScalarsComplexMap (A := R₁) (A' := R₁)
          (B := CommAlgCat.of R₁ B₁) (B' := CommAlgCat.of R₁ C₁)
          (IsScalarTower.toAlgHom R₁ B₁ C₁) ≫
        Stacks.CommAlgCat.cotangentComplexBaseRingMap R₁ A₁ C₁) i) →
      Epi (HomologicalComplex.homologyMap (((Stacks.sheafModuleFiberOfCommRing p B').mapHomologicalComplex
        (ComplexShape.up ℤ)).map (cotangentTransferComplexMap φ φ' g a comm)) i) := by
  let Aq := (q.presheafFiber (A := CommRingCat.{w})).obj A.obj
  let Ap := (p.presheafFiber (A := CommRingCat.{w})).obj A'.obj
  let Bq := (q.presheafFiber (A := CommRingCat.{w})).obj B.obj
  let Bp := (p.presheafFiber (A := CommRingCat.{w})).obj B'.obj
  letI : Algebra Aq Bq := ((q.presheafFiber (A := CommRingCat.{w})).map φ.hom).hom.toAlgebra
  letI : Algebra Ap Bp := ((p.presheafFiber (A := CommRingCat.{w})).map φ'.hom).hom.toAlgebra
  letI : Algebra Aq Ap := α.toAlgebra
  letI : Algebra Bq Bp := β.toAlgebra
  letI : Algebra Aq Bp :=
    (β.comp ((q.presheafFiber (A := CommRingCat.{w})).map φ.hom).hom).toAlgebra
  haveI : IsScalarTower Aq Ap Bp :=
    IsScalarTower.of_algebraMap_eq fun r => (DFunLike.congr_fun hsq r).symm
  haveI : IsScalarTower Aq Bq Bp := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨hA⟩ := arrowIso_stalk_transferMap_of_let φ φ' g a comm p
    (Arrow.mk (Stacks.CommAlgCat.cotangentExtendScalarsComplexMap
        (A := Aq) (A' := Aq) (B := CommAlgCat.of Aq Bq) (B' := CommAlgCat.of Aq Bp)
        (IsScalarTower.toAlgHom Aq Bq Bp) ≫
      Stacks.CommAlgCat.cotangentComplexBaseRingMap.{w} Aq Ap Bp))
    (arrowIso_stalk_ringedToposCotangent_fundamental φ φ' g a comm p q e_stalk α β hα hβ hsq)
  have hT := fundamentalComplexMap_transport_of_ringEquiv
    (R₂ := Aq) (A₂ := Ap) (B₂ := Bq) (C₂ := Bp) ρR ρA ρB ρC hRA hRB hAC hBC
  exact ⟨fun hqi => (quasiIso_iff_of_arrow_mk_iso _ _ hA).mpr (hT.1 hqi),
    fun i hi => epi_homologyMap_of_arrowIso hA.symm i (hT.2 i hi)⟩

/-- At a matched pair of points of a commutative square of ringed topoi, let `α` and `β` be the
stalk ring maps of the base and of the total spaces. If four rings with maps between them are
identified with the four stalk rings compatibly, and the fundamental composite of cotangent
complexes of the four rings is a quasi-isomorphism, then the stalk of the cotangent comparison
map of the square is a quasi-isomorphism. -/
theorem quasiIso_stalk_transferMap_of_ringModel
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [J.HasSheafCompose (forget RingCat.{w})] [K.HasSheafCompose (forget RingCat.{w})]
    [J.HasSheafCompose (forget AddCommGrpCat.{w})] [K.HasSheafCompose (forget AddCommGrpCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {A B : Sheaf J CommRingCat.{w}} {A' B' : Sheaf K CommRingCat.{w}}
    (φ : A ⟶ B) (φ' : A' ⟶ B') (g : RingedToposMorphism B B')
    (a : (ringedInverseImage g.geometric).obj A ⟶ A')
    (comm : (ringedInverseImage g.geometric).map φ ≫ g.structureMap = a ≫ φ')
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B'))]
    (p : K.Point.{w}) (q : J.Point.{w})
    (e_stalk : q.sheafFiber (A := Type w) ≅ g.geometric.L ⋙ p.sheafFiber (A := Type w))
    (α : (q.presheafFiber (A := CommRingCat.{w})).obj A.obj →+*
      (p.presheafFiber (A := CommRingCat.{w})).obj A'.obj)
    (β : (q.presheafFiber (A := CommRingCat.{w})).obj B.obj →+*
      (p.presheafFiber (A := CommRingCat.{w})).obj B'.obj)
    (hα : ∀ (V : C) (y : q.fiber.obj V) (r : A.obj.obj (op V)),
      α ((q.toPresheafFiber V y A.obj).hom r) =
        (p.presheafFiberCompIso (forget CommRingCat.{w})).hom.app A'.obj
          ((p.sheafFiber (A := Type w)).map
            (g.geometric.adj.counit.app ((sheafCompose K (forget CommRingCat.{w})).obj A'))
            (e_stalk.hom.app (g.geometric.R.obj ((sheafCompose K (forget CommRingCat.{w})).obj A'))
              (q.toPresheafFiber V y
                (g.geometric.R.obj ((sheafCompose K (forget CommRingCat.{w})).obj A')).obj
                (((RingedToposMorphism.ringedInverseDirectAdjunction g.geometric).homEquiv
                  A A' a).hom.app (op V) r)))))
    (hβ : ∀ (V : C) (y : q.fiber.obj V) (r : B.obj.obj (op V)),
      β ((q.toPresheafFiber V y B.obj).hom r) =
        (p.presheafFiberCompIso (forget CommRingCat.{w})).hom.app B'.obj
          ((p.sheafFiber (A := Type w)).map
            (g.geometric.adj.counit.app ((sheafCompose K (forget CommRingCat.{w})).obj B'))
            (e_stalk.hom.app (g.geometric.R.obj ((sheafCompose K (forget CommRingCat.{w})).obj B'))
              (q.toPresheafFiber V y
                (g.geometric.R.obj ((sheafCompose K (forget CommRingCat.{w})).obj B')).obj
                (((RingedToposMorphism.ringedInverseDirectAdjunction g.geometric).homEquiv
                  B B' g.structureMap).hom.app (op V) r)))))
    (hsq : ((p.presheafFiber (A := CommRingCat.{w})).map φ'.hom).hom.comp α =
      β.comp ((q.presheafFiber (A := CommRingCat.{w})).map φ.hom).hom)
    {R₁ A₁ B₁ C₁ : Type v} [CommRing R₁] [CommRing A₁] [CommRing B₁] [CommRing C₁]
    [Algebra R₁ A₁] [Algebra R₁ B₁] [Algebra R₁ C₁] [Algebra A₁ C₁] [Algebra B₁ C₁]
    [IsScalarTower R₁ A₁ C₁] [IsScalarTower R₁ B₁ C₁]
    (ρR : R₁ ≃+* (q.presheafFiber (A := CommRingCat.{w})).obj A.obj)
    (ρA : A₁ ≃+* (p.presheafFiber (A := CommRingCat.{w})).obj A'.obj)
    (ρB : B₁ ≃+* (q.presheafFiber (A := CommRingCat.{w})).obj B.obj)
    (ρC : C₁ ≃+* (p.presheafFiber (A := CommRingCat.{w})).obj B'.obj)
    (hRA : ∀ r, ρA (algebraMap R₁ A₁ r) = α (ρR r))
    (hRB : ∀ r, ρB (algebraMap R₁ B₁ r) =
      ((q.presheafFiber (A := CommRingCat.{w})).map φ.hom).hom (ρR r))
    (hAC : ∀ r, ρC (algebraMap A₁ C₁ r) =
      ((p.presheafFiber (A := CommRingCat.{w})).map φ'.hom).hom (ρA r))
    (hBC : ∀ r, ρC (algebraMap B₁ C₁ r) = β (ρB r))
    (hqi : QuasiIso
      (Stacks.CommAlgCat.cotangentExtendScalarsComplexMap (A := R₁) (A' := R₁)
          (B := CommAlgCat.of R₁ B₁) (B' := CommAlgCat.of R₁ C₁)
          (IsScalarTower.toAlgHom R₁ B₁ C₁) ≫
        Stacks.CommAlgCat.cotangentComplexBaseRingMap R₁ A₁ C₁)) :
    QuasiIso (((Stacks.sheafModuleFiberOfCommRing p B').mapHomologicalComplex
      (ComplexShape.up ℤ)).map (cotangentTransferComplexMap φ φ' g a comm)) :=
  (stalk_transferMap_transport_of_ringModel φ φ' g a comm p q e_stalk α β hα hβ hsq
    ρR ρA ρB ρC hRA hRB hAC hBC).1 hqi

end HodgeAtoms.Stack
