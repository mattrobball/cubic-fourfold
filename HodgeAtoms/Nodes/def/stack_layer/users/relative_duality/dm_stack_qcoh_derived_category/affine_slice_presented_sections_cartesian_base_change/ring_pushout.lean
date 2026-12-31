module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.RingTheory.IsTensorProduct
public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.structure_sheaf
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_cover_descent
import HodgeAtoms.Nodes.«def».stack_layer.represented_global_sections_evaluation
import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map
import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map.api

public section

noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped IsMulCommutative TensorProduct

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- On the slice of the small étale site of a stack in groupoids over schemes, a commutative
square of affine objects whose underlying square of algebraic spaces is cartesian gives a pushout
square of the rings of sections of the structure sheaf. -/
@[blueprint "def.stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_slice_presented_sections_cartesian_base_change_ring_pushout"]
theorem affineSlice_cartesianSections_isPushout (X : SchPseudofunctor.{u})
    {U : AlgebraicSpaceEtaleObject X} {T V Y Z : Over U}
    (p : V ⟶ T) (f : Y ⟶ T) (a : Z ⟶ Y) (b : Z ⟶ V)
    (hT : IsAffineEtaleObject T.left) (hV : IsAffineEtaleObject V.left)
    (hY : IsAffineEtaleObject Y.left) (hZ : IsAffineEtaleObject Z.left)
    (w : a ≫ f = b ≫ p)
    (hpb : IsPullback (EtaleSiteHom.φ a.left).hom (EtaleSiteHom.φ b.left).hom
      (EtaleSiteHom.φ f.left).hom (EtaleSiteHom.φ p.left).hom)
    [IsMulCommutative (((structureSheaf X).over U).obj.obj (op T))] [IsMulCommutative (((structureSheaf X).over U).obj.obj (op V))]
    [IsMulCommutative (((structureSheaf X).over U).obj.obj (op Y))] [IsMulCommutative (((structureSheaf X).over U).obj.obj (op Z))] :
    let O := (structureSheaf X).over U
    letI : Algebra (O.obj.obj (op T)) (O.obj.obj (op V)) := (O.obj.map p.op).hom.toAlgebra
    letI : Algebra (O.obj.obj (op T)) (O.obj.obj (op Y)) := (O.obj.map f.op).hom.toAlgebra
    letI : Algebra (O.obj.obj (op Y)) (O.obj.obj (op Z)) := (O.obj.map a.op).hom.toAlgebra
    letI : Algebra (O.obj.obj (op V)) (O.obj.obj (op Z)) := (O.obj.map b.op).hom.toAlgebra
    letI : Algebra (O.obj.obj (op T)) (O.obj.obj (op Z)) := (O.obj.map (a ≫ f).op).hom.toAlgebra
    ∀ [IsScalarTower (O.obj.obj (op T)) (O.obj.obj (op Y)) (O.obj.obj (op Z))]
      [IsScalarTower (O.obj.obj (op T)) (O.obj.obj (op V)) (O.obj.obj (op Z))],
      Algebra.IsPushout (O.obj.obj (op T)) (O.obj.obj (op V)) (O.obj.obj (op Y))
        (O.obj.obj (op Z)) := by
  intro hO ht1 ht2
  obtain ⟨AT, hAT, ⟨eT⟩⟩ := hT
  obtain ⟨AV, hAV, ⟨eV⟩⟩ := hV
  obtain ⟨AY, hAY, ⟨eY⟩⟩ := hY
  obtain ⟨AZ, hAZ, ⟨eZ⟩⟩ := hZ
  haveI : IsAffine AT := hAT
  haveI : IsAffine AV := hAV
  haveI : IsAffine AY := hAY
  haveI : IsAffine AZ := hAZ
  letI : Algebra (hO.obj.obj (op T)) (hO.obj.obj (op V)) := (hO.obj.map p.op).hom.toAlgebra
  letI : Algebra (hO.obj.obj (op T)) (hO.obj.obj (op Y)) := (hO.obj.map f.op).hom.toAlgebra
  letI : Algebra (hO.obj.obj (op Y)) (hO.obj.obj (op Z)) := (hO.obj.map a.op).hom.toAlgebra
  letI : Algebra (hO.obj.obj (op V)) (hO.obj.obj (op Z)) := (hO.obj.map b.op).hom.toAlgebra
  letI : Algebra (hO.obj.obj (op T)) (hO.obj.obj (op Z)) := (hO.obj.map (a ≫ f).op).hom.toAlgebra
  haveI := ht1
  haveI := ht2
  have hSheaf : Presheaf.IsSheaf (etaleTopology X)
      (structurePresheaf X ⋙ forget₂ CommRingCat RingCat) := by
    apply (Presheaf.isSheaf_iff_isSheaf_forget
      (J := etaleTopology X)
      (P' := structurePresheaf X ⋙ forget₂ CommRingCat RingCat)
      (s := forget RingCat)).2
    rw [CategoryTheory.isSheaf_iff_isSheaf_of_type]
    rw [etaleTopology, Precoverage.isSheaf_toGrothendieck_iff]
    intro V W f R hR
    exact structurePresheaf_etaleCoverDescent X f R hR
  haveI : IsIso (toSheafify (etaleTopology X)
      (structurePresheaf X ⋙ forget₂ CommRingCat RingCat)) :=
    isIso_toSheafify _ hSheaf
  let sheafEquiv : ∀ W : AlgebraicSpaceEtaleObject X,
      globalFunctions W.V.obj ≃+* ((structureSheaf X).obj.obj (op W)) :=
    fun W => (asIso ((toSheafify (etaleTopology X)
        (structurePresheaf X ⋙ forget₂ CommRingCat RingCat)).app (op W))).ringCatIsoToRingEquiv
  have sheafCompat : ∀ {W' W : AlgebraicSpaceEtaleObject X}
      (m : W' ⟶ W) (t : globalFunctions W.V.obj),
      sheafEquiv W' (globalFunctionsMap (EtaleSiteHom.φ m).hom t) =
        ((structureSheaf X).obj.map m.op).hom (sheafEquiv W t) := by
    intro W' W m t
    have h := (toSheafify (etaleTopology X)
      (structurePresheaf X ⋙ forget₂ CommRingCat RingCat)).naturality m.op
    have ht := ConcreteCategory.congr_hom h t
    exact ht
  let presheafIso : ∀ {W : AlgebraicSpaceEtaleObject X} {A : Scheme.{u}},
      (W.V ≅ AlgSpace.ofScheme.obj A) → (W.V.obj ≅ yoneda.obj A) :=
    fun {W A} e => ⟨e.hom.hom, e.inv.hom,
      congrArg InducedCategory.Hom.hom e.hom_inv_id,
      by
        change e.inv.hom ≫ e.hom.hom = 𝟙 (AlgSpace.ofScheme.obj A).obj
        exact congrArg InducedCategory.Hom.hom e.inv_hom_id⟩
  let gfEquiv : ∀ {W : Scheme.{u}ᵒᵖ ⥤ Type u} {A : Scheme.{u}},
      (W ≅ yoneda.obj A) → (globalFunctions W ≃+* Γ(A, ⊤)) :=
    fun {W A} e => (RingEquiv.ofRingHom (globalFunctionsMap e.inv) (globalFunctionsMap e.hom)
      (by
        show (globalFunctionsMap e.inv).comp (globalFunctionsMap e.hom) = RingHom.id _
        rw [globalFunctionsMap_comp, e.inv_hom_id]
        exact globalFunctionsMap_id _)
      (by
        show (globalFunctionsMap e.hom).comp (globalFunctionsMap e.inv) = RingHom.id _
        rw [globalFunctionsMap_comp, e.hom_inv_id]
        exact globalFunctionsMap_id _)).trans (representedGlobalSectionsEvaluation A)
  have gfCompat : ∀ {W' W : AlgebraicSpaceEtaleObject X}
      {A' A : Scheme.{u}} (e' : W'.V ≅ AlgSpace.ofScheme.obj A')
      (e : W.V ≅ AlgSpace.ofScheme.obj A) (m : W' ⟶ W) (s : globalFunctions W.V.obj),
      gfEquiv (presheafIso e') (globalFunctionsMap (EtaleSiteHom.φ m).hom s) =
        (yoneda.preimage ((presheafIso e').inv ≫ (EtaleSiteHom.φ m).hom ≫
          (presheafIso e).hom)).appTop.hom (gfEquiv (presheafIso e) s) := by
    intro W' W A' A e' e m s
    let pU : W.V.obj ≅ yoneda.obj A := presheafIso e
    let pV : W'.V.obj ≅ yoneda.obj A' := presheafIso e'
    let g : A' ⟶ A := yoneda.preimage (pV.inv ≫ (EtaleSiteHom.φ m).hom ≫ pU.hom)
    have hg : yoneda.map g = pV.inv ≫ (EtaleSiteHom.φ m).hom ≫ pU.hom := yoneda.map_preimage _
    have key : W.V.obj.map g.op (e.inv.hom.app (op A) (𝟙 A)) =
        (EtaleSiteHom.φ m).hom.app (op A') (e'.inv.hom.app (op A') (𝟙 A')) := by
      have h1 : W.V.obj.map g.op (e.inv.hom.app (op A) (𝟙 A)) =
          e.inv.hom.app (op A') ((yoneda.obj A).map g.op (𝟙 A)) :=
        (NatTrans.naturality_apply (F := yoneda.obj A) (G := W.V.obj) e.inv.hom g.op (𝟙 A)).symm
      rw [h1]
      have h2 : (yoneda.map g).app (op A') (𝟙 A') =
          e.hom.hom.app (op A') ((EtaleSiteHom.φ m).hom.app (op A') (e'.inv.hom.app (op A') (𝟙 A'))) := by
        rw [hg]; rfl
      have h3 : ∀ y, e.inv.hom.app (op A') (e.hom.hom.app (op A') y) = y := fun y => by
        have := congrArg InducedCategory.Hom.hom e.hom_inv_id
        change e.hom.hom ≫ e.inv.hom = 𝟙 _ at this
        exact congrArg (fun t => t.app (op A') y) this
      have h4 : (yoneda.obj A).map g.op (𝟙 A) = (yoneda.map g).app (op A') (𝟙 A') := by
        simp
      rw [h4, h2, h3]
    have hs := s.2 (j := Functor.elementsMk W.V.obj (op A) (e.inv.hom.app (op A) (𝟙 A)))
      (j' := Functor.elementsMk W.V.obj (op A')
        ((EtaleSiteHom.φ m).hom.app (op A') (e'.inv.hom.app (op A') (𝟙 A'))))
      { hom := g.op, map_val := key }
    change (globalFunctionsMap (presheafIso e').inv
        (globalFunctionsMap (EtaleSiteHom.φ m).hom s)).1
        (Functor.elementsMk (yoneda.obj A') (op A') (𝟙 A')) =
      g.appTop.hom ((globalFunctionsMap (presheafIso e).inv s).1
        (Functor.elementsMk (yoneda.obj A) (op A) (𝟙 A)))
    rw [globalFunctionsMap_apply_val, globalFunctionsMap_apply_val, globalFunctionsMap_apply_val]
    change s.1 (Functor.elementsMk W.V.obj (op A')
        ((EtaleSiteHom.φ m).hom.app (op A') (e'.inv.hom.app (op A') (𝟙 A')))) =
      g.appTop.hom (s.1 (Functor.elementsMk W.V.obj (op A) (e.inv.hom.app (op A) (𝟙 A))))
    rw [← hs]
    simp
    rfl
  have tauCompat : ∀ {W' W : AlgebraicSpaceEtaleObject X}
      {A' A : Scheme.{u}} (e' : W'.V ≅ AlgSpace.ofScheme.obj A')
      (e : W.V ≅ AlgSpace.ofScheme.obj A) (m : W' ⟶ W)
      (s : ((structureSheaf X).obj.obj (op W))),
      gfEquiv (presheafIso e') ((sheafEquiv W').symm
        (((structureSheaf X).obj.map m.op).hom s)) =
        (yoneda.preimage ((presheafIso e').inv ≫ (EtaleSiteHom.φ m).hom ≫
          (presheafIso e).hom)).appTop.hom
          (gfEquiv (presheafIso e) ((sheafEquiv W).symm s)) := by
    intro W' W A' A e' e m s
    have h1 : (sheafEquiv W').symm
        (((structureSheaf X).obj.map m.op).hom s) =
        globalFunctionsMap (EtaleSiteHom.φ m).hom ((sheafEquiv W).symm s) := by
      apply (sheafEquiv W').injective
      rw [RingEquiv.apply_symm_apply, sheafCompat m, RingEquiv.apply_symm_apply]
    rw [h1]
    exact gfCompat e' e m _
  let gp : AV ⟶ AT := yoneda.preimage ((presheafIso eV).inv ≫ (EtaleSiteHom.φ p.left).hom ≫
    (presheafIso eT).hom)
  let gf : AY ⟶ AT := yoneda.preimage ((presheafIso eY).inv ≫ (EtaleSiteHom.φ f.left).hom ≫
    (presheafIso eT).hom)
  let ga : AZ ⟶ AY := yoneda.preimage ((presheafIso eZ).inv ≫ (EtaleSiteHom.φ a.left).hom ≫
    (presheafIso eY).hom)
  let gb : AZ ⟶ AV := yoneda.preimage ((presheafIso eZ).inv ≫ (EtaleSiteHom.φ b.left).hom ≫
    (presheafIso eV).hom)
  have hgp : yoneda.map gp = (presheafIso eV).inv ≫ (EtaleSiteHom.φ p.left).hom ≫
      (presheafIso eT).hom := yoneda.map_preimage _
  have hgf : yoneda.map gf = (presheafIso eY).inv ≫ (EtaleSiteHom.φ f.left).hom ≫
      (presheafIso eT).hom := yoneda.map_preimage _
  have hga : yoneda.map ga = (presheafIso eZ).inv ≫ (EtaleSiteHom.φ a.left).hom ≫
      (presheafIso eY).hom := yoneda.map_preimage _
  have hgb : yoneda.map gb = (presheafIso eZ).inv ≫ (EtaleSiteHom.φ b.left).hom ≫
      (presheafIso eV).hom := yoneda.map_preimage _
  have hpbY : IsPullback (yoneda.map ga) (yoneda.map gb) (yoneda.map gf) (yoneda.map gp) :=
    hpb.of_iso (presheafIso eZ) (presheafIso eY) (presheafIso eV) (presheafIso eT)
      (by rw [hga]; simp [Category.assoc])
      (by rw [hgb]; simp [Category.assoc])
      (by rw [hgf]; simp [Category.assoc])
      (by rw [hgp]; simp [Category.assoc])
  have hpbS : IsPullback ga gb gf gp := hpbY.of_map_of_faithful (F := yoneda.{u})
  have hpoΓ : IsPushout gf.appTop gp.appTop ga.appTop gb.appTop :=
    isPushout_appTop_of_isPullback hpbS
  let tau : ∀ (W : AlgebraicSpaceEtaleObject X) {A : Scheme.{u}},
      (W.V ≅ AlgSpace.ofScheme.obj A) →
      (((structureSheaf X).obj.obj (op W)) ≃+* Γ(A, ⊤)) :=
    fun W {A} e => (sheafEquiv W).symm.trans (gfEquiv (presheafIso e))
  have tauCompat' : ∀ {W' W : AlgebraicSpaceEtaleObject X}
      {A' A : Scheme.{u}} (e' : W'.V ≅ AlgSpace.ofScheme.obj A')
      (e : W.V ≅ AlgSpace.ofScheme.obj A) (m : W' ⟶ W)
      (s : ((structureSheaf X).obj.obj (op W))),
      tau W' e' (((structureSheaf X).obj.map m.op).hom s) =
        (yoneda.preimage ((presheafIso e').inv ≫ (EtaleSiteHom.φ m).hom ≫
          (presheafIso e).hom)).appTop.hom (tau W e s) := by
    intro W' W A' A e' e m s
    exact tauCompat e' e m s
  -- algebras on the Γ rings from the scheme maps
  letI : Algebra Γ(AT, ⊤) Γ(AV, ⊤) := gp.appTop.hom.toAlgebra
  letI : Algebra Γ(AT, ⊤) Γ(AY, ⊤) := gf.appTop.hom.toAlgebra
  letI : Algebra Γ(AY, ⊤) Γ(AZ, ⊤) := ga.appTop.hom.toAlgebra
  letI : Algebra Γ(AV, ⊤) Γ(AZ, ⊤) := gb.appTop.hom.toAlgebra
  letI : Algebra Γ(AT, ⊤) Γ(AZ, ⊤) :=
    (ga.appTop.hom.comp gf.appTop.hom).toAlgebra
  letI : IsScalarTower Γ(AT, ⊤) Γ(AY, ⊤) Γ(AZ, ⊤) :=
    IsScalarTower.of_algebraMap_eq fun x => rfl
  letI : IsScalarTower Γ(AT, ⊤) Γ(AV, ⊤) Γ(AZ, ⊤) :=
    IsScalarTower.of_algebraMap_eq fun x => by
      have h := congrArg Scheme.Hom.appTop hpbS.w
      exact ConcreteCategory.congr_hom h x
  have hpoΓiso : Algebra.IsPushout Γ(AT, ⊤) Γ(AY, ⊤) Γ(AV, ⊤) Γ(AZ, ⊤) :=
    CommRingCat.isPushout_iff_isPushout.mp hpoΓ
  have hpoΓiso2 : Algebra.IsPushout Γ(AT, ⊤) Γ(AV, ⊤) Γ(AY, ⊤) Γ(AZ, ⊤) :=
    hpoΓiso.symm
  let eΓ := Algebra.IsPushout.equiv Γ(AT, ⊤) Γ(AV, ⊤) Γ(AY, ⊤) Γ(AZ, ⊤)
  -- mixed algebras via tau
  letI : Algebra (hO.obj.obj (op T)) Γ(AT, ⊤) :=
    (tau T.left eT).toRingHom.toAlgebra
  letI : Algebra (hO.obj.obj (op T)) Γ(AV, ⊤) :=
    (gp.appTop.hom.comp (tau T.left eT).toRingHom).toAlgebra
  letI : Algebra (hO.obj.obj (op T)) Γ(AY, ⊤) :=
    (gf.appTop.hom.comp (tau T.left eT).toRingHom).toAlgebra
  letI : Algebra (hO.obj.obj (op V)) Γ(AV, ⊤) :=
    (tau V.left eV).toRingHom.toAlgebra
  letI : Algebra (hO.obj.obj (op V)) Γ(AZ, ⊤) :=
    (gb.appTop.hom.comp (tau V.left eV).toRingHom).toAlgebra
  letI : Algebra (hO.obj.obj (op Y)) Γ(AY, ⊤) :=
    (tau Y.left eY).toRingHom.toAlgebra
  letI : Algebra (hO.obj.obj (op T)) Γ(AZ, ⊤) :=
    (gb.appTop.hom.comp (gp.appTop.hom.comp (tau T.left eT).toRingHom)).toAlgebra
  letI : IsScalarTower (hO.obj.obj (op T))
      (hO.obj.obj (op V)) Γ(AV, ⊤) :=
    IsScalarTower.of_algebraMap_eq fun s => (tauCompat' eV eT p.left s).symm
  letI : IsScalarTower (hO.obj.obj (op T))
      (hO.obj.obj (op Y)) Γ(AY, ⊤) :=
    IsScalarTower.of_algebraMap_eq fun s => (tauCompat' eY eT f.left s).symm
  letI : IsScalarTower (hO.obj.obj (op T))
      (hO.obj.obj (op V)) Γ(AZ, ⊤) :=
    IsScalarTower.of_algebraMap_eq fun s =>
      (congrArg gb.appTop.hom (tauCompat' eV eT p.left s)).symm
  -- tau V as an RV-algebra equiv
  let eVlin : (hO.obj.obj (op V)) ≃ₐ[(hO.obj.obj (op V))] Γ(AV, ⊤) :=
    AlgEquiv.ofCommutes (e := tau V.left eV) fun v => rfl
  -- tau Y as an RT-algebra equiv
  let eYlin : (hO.obj.obj (op Y)) ≃ₐ[(hO.obj.obj (op T))] Γ(AY, ⊤) :=
    AlgEquiv.ofCommutes (e := tau Y.left eY) fun s => tauCompat' eY eT f.left s
  -- tau Z as an RV-algebra equiv
  let eZlin : (hO.obj.obj (op Z)) ≃ₐ[(hO.obj.obj (op V))] Γ(AZ, ⊤) :=
    AlgEquiv.ofCommutes (e := tau Z.left eZ) fun v => tauCompat' eZ eV b.left v
  -- eΓ as an RV-algebra equiv
  have heΓ : ∀ v : (hO.obj.obj (op V)),
      eΓ (algebraMap _ _ v) = algebraMap (hO.obj.obj (op V)) Γ(AZ, ⊤) v := by
    intro v
    rw [show eΓ (algebraMap _ _ v) =
        algebraMap Γ(AV, ⊤) Γ(AZ, ⊤) (tau V.left eV v) from by
      simp [eΓ, Algebra.IsPushout.equiv_tmul]
      rfl]
    rfl
  let eΓlin : (Γ(AV, ⊤) ⊗[Γ(AT, ⊤)] Γ(AY, ⊤)) ≃ₐ[(hO.obj.obj (op V))] Γ(AZ, ⊤) :=
    AlgEquiv.ofCommutes (e := eΓ.toRingEquiv) heΓ
  -- ring-change tensor congr as an RV-linear equiv
  let ψ : Γ(AT, ⊤) →+* (hO.obj.obj (op T)) := (tau T.left eT).symm.toRingHom
  letI : RingHomInvPair (algebraMap (hO.obj.obj (op T)) Γ(AT, ⊤)) ψ :=
    ⟨by ext x
        show (tau T.left eT).symm (tau T.left eT x) = x
        exact RingEquiv.symm_apply_apply _ _,
     by ext x
        show tau T.left eT ((tau T.left eT).symm x) = x
        exact RingEquiv.apply_symm_apply _ _⟩
  letI : RingHomInvPair ψ (algebraMap (hO.obj.obj (op T)) Γ(AT, ⊤)) :=
    ⟨by ext x
        show tau T.left eT ((tau T.left eT).symm x) = x
        exact RingEquiv.apply_symm_apply _ _,
     by ext x
        show (tau T.left eT).symm (tau T.left eT x) = x
        exact RingEquiv.symm_apply_apply _ _⟩
  let eΓV : Γ(AV, ⊤) ≃ₛₗ[algebraMap (hO.obj.obj (op T)) Γ(AT, ⊤)] Γ(AV, ⊤) :=
    { toFun := id
      map_add' := fun x y => rfl
      map_smul' := fun s x => rfl
      invFun := id
      left_inv := fun x => rfl
      right_inv := fun x => rfl }
  let eΓY : Γ(AY, ⊤) ≃ₛₗ[algebraMap (hO.obj.obj (op T)) Γ(AT, ⊤)] Γ(AY, ⊤) :=
    { toFun := id
      map_add' := fun x y => rfl
      map_smul' := fun s x => rfl
      invFun := id
      left_inv := fun x => rfl
      right_inv := fun x => rfl }
  let E2 := TensorProduct.congr eΓV eΓY
  let E2lin : (Γ(AV, ⊤) ⊗[(hO.obj.obj (op T))] Γ(AY, ⊤)) ≃ₗ[(hO.obj.obj (op V))]
      (Γ(AV, ⊤) ⊗[Γ(AT, ⊤)] Γ(AY, ⊤)) :=
    LinearEquiv.ofLinearMap
      { toFun := E2, map_add' := E2.map_add, map_smul' := fun v z => by
          induction z using TensorProduct.inductionOn with
          | tmul x y =>
              simp [E2, eΓV, eΓY, TensorProduct.congr_tmul, TensorProduct.smul_tmul,
                Algebra.smul_def]
          | add x y hx hy => simp [smul_add, map_add, hx, hy] }
      { toFun := E2.symm, map_add' := E2.symm.map_add, map_smul' := fun v z => by
          induction z using TensorProduct.inductionOn with
          | tmul x y =>
              simp [E2, eΓV, eΓY, TensorProduct.congr_tmul, TensorProduct.smul_tmul,
                Algebra.smul_def]
          | add x y hx hy => simp [smul_add, map_add, hx, hy] }
      (by refine LinearMap.ext fun x => ?_
          induction x using TensorProduct.inductionOn with
          | tmul a b => simp [E2, TensorProduct.congr_tmul]
          | add x y hx hy => simp [map_add, hx, hy])
      (by refine LinearMap.ext fun x => ?_
          induction x using TensorProduct.inductionOn with
          | tmul a b => simp [E2, TensorProduct.congr_tmul]
          | add x y hx hy => simp [map_add, hx, hy])
  let E1 := TensorProduct.AlgebraTensorModule.congr eVlin.toLinearEquiv eYlin.toLinearEquiv
  let E : ((hO.obj.obj (op V)) ⊗[(hO.obj.obj (op T))] (hO.obj.obj (op Y))) ≃ₗ[(hO.obj.obj (op V))]
      (hO.obj.obj (op Z)) :=
    ((E1.trans E2lin).trans eΓlin.toLinearEquiv).trans eZlin.symm.toLinearEquiv
  refine ⟨IsBaseChange.of_equiv E fun y => ?_⟩
  have hE : E (1 ⊗ₜ[(hO.obj.obj (op T))] y) =
      (tau Z.left eZ).symm (ga.appTop.hom (tau Y.left eY y)) := by
    simp [E, E1, E2lin, eΓlin, eΓ, eYlin, eZlin, E2, eΓV, eΓY, TensorProduct.congr_tmul,
      Algebra.IsPushout.equiv_tmul, RingHom.algebraMap_toAlgebra]
    rfl
  rw [hE, ← tauCompat' eZ eY a.left y, RingEquiv.symm_apply_apply]
  rfl

end HodgeAtoms.Stack
