module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.module_system
public import TauCeti.AlgebraicGeometry.LineBundle.Power

public noncomputable section
open CategoryTheory Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry
namespace HodgeAtoms.Stack
universe u

variable {B : Scheme.{u}} (Y : Over B) (n : ℕ)

/-- A line bundle on the source curve of every marked map to `Y`, with isomorphisms along
cartesian maps of marked maps that respect identities and composition. -/
structure MarkedLineSystem where
  /-- The line bundle on the source curve. -/
  sheaf : ∀ (S : Over B) (x : MarkedMapObject Y.hom S.hom n), InvertibleSheaf x.of.obj.curve.total
  /-- The isomorphism along a cartesian map. -/
  iso : ∀ {S T : Over B} {a : S ⟶ T} {y : MarkedMapObject Y.hom S.hom n}
    {x : MarkedMapObject Y.hom T.hom n} (c : MarkedCartesianMap a y x),
      (InvertibleSheaf.pullback c.hom).obj (sheaf T x) ≅ sheaf S y
  /-- The isomorphism along the identity. -/
  iso_id : ∀ {S : Over B} (y : MarkedMapObject Y.hom S.hom n),
    iso (MarkedCartesianMap.id y) =
      eqToIso (congrArg (fun k => (InvertibleSheaf.pullback k).obj (sheaf S y))
        (MarkedCartesianMap.id_hom y)) ≪≫ (InvertibleSheaf.pullbackId _).app (sheaf S y)
  /-- The isomorphism along a composite. -/
  iso_comp : ∀ {R S T : Over B} {a₁ : R ⟶ S} {a₂ : S ⟶ T} {z : MarkedMapObject Y.hom R.hom n}
    {y : MarkedMapObject Y.hom S.hom n} {x : MarkedMapObject Y.hom T.hom n}
    (c₁ : MarkedCartesianMap a₁ z y) (c₂ : MarkedCartesianMap a₂ y x),
    iso (c₁.comp c₂) =
      eqToIso (congrArg (fun k => (InvertibleSheaf.pullback k).obj (sheaf T x))
        (MarkedCartesianMap.comp_hom c₁ c₂)) ≪≫
        ((InvertibleSheaf.pullbackComp c₁.hom c₂.hom).app (sheaf T x)).symm ≪≫
          (InvertibleSheaf.pullback c₁.hom).mapIso (iso c₂) ≪≫ iso c₁

variable {Y n}

namespace MarkedLineSystem

/-- The line bundles pulled back from one line bundle on the target. -/
def ofTarget (N : InvertibleSheaf Y.left) : MarkedLineSystem Y n where
  sheaf _ x := (InvertibleSheaf.pullback (x.of.obj.map ≫ pullback.fst _ _)).obj N
  iso c := (InvertibleSheaf.pullbackCompIsoOfEq c.target).app N
  iso_id y := by
    have key : ∀ {C : Scheme.{u}} (g : C ⟶ Y.left) (k : C ⟶ C) (hk : k = 𝟙 C) (w : k ≫ g = g),
        (InvertibleSheaf.pullbackCompIsoOfEq w).app N =
          eqToIso (congrArg (fun k => (InvertibleSheaf.pullback k).obj
            ((InvertibleSheaf.pullback g).obj N)) hk) ≪≫
            (InvertibleSheaf.pullbackId _).app ((InvertibleSheaf.pullback g).obj N) := by
      intro C g k hk w
      subst hk
      rw [eqToIso_refl, Iso.refl_trans]
      exact InvertibleSheaf.pullbackCompIsoOfEq_id g N
    exact key _ _ (MarkedCartesianMap.id_hom y) (MarkedCartesianMap.id y).target
  iso_comp {R S T a₁ a₂ z y x} c₁ c₂ := by
    have key : ∀ {C₁ C₂ C₃ : Scheme.{u}} (u₁ : C₁ ⟶ C₂) (u₂ : C₂ ⟶ C₃) (k : C₁ ⟶ C₃)
        (hk : k = u₁ ≫ u₂) (g₁ : C₁ ⟶ Y.left) (g₂ : C₂ ⟶ Y.left) (g₃ : C₃ ⟶ Y.left)
        (w₁ : u₁ ≫ g₂ = g₁) (w₂ : u₂ ≫ g₃ = g₂) (w : k ≫ g₃ = g₁),
        (InvertibleSheaf.pullbackCompIsoOfEq w).app N =
          eqToIso (congrArg (fun k => (InvertibleSheaf.pullback k).obj
            ((InvertibleSheaf.pullback g₃).obj N)) hk) ≪≫
            ((InvertibleSheaf.pullbackComp u₁ u₂).app ((InvertibleSheaf.pullback g₃).obj N)).symm ≪≫
            (InvertibleSheaf.pullback u₁).mapIso ((InvertibleSheaf.pullbackCompIsoOfEq w₂).app N) ≪≫
              (InvertibleSheaf.pullbackCompIsoOfEq w₁).app N := by
      intro C₁ C₂ C₃ u₁ u₂ k hk g₁ g₂ g₃ w₁ w₂ w
      subst hk
      rw [eqToIso_refl, Iso.refl_trans, InvertibleSheaf.pullbackCompIsoOfEq_comp w₂ w₁ N,
        Iso.symm_self_id_assoc]
    exact key _ _ _ (MarkedCartesianMap.comp_hom c₁ c₂) _ _ _ c₁.target c₂.target
      (c₁.comp c₂).target

/-- The tensor product of two isomorphisms of line bundles. -/
def tensorIso {X : Scheme.{u}} {L L' K K' : InvertibleSheaf X} (α : L ≅ L') (β : K ≅ K') :
    L.tensorProduct K ≅ L'.tensorProduct K' :=
  InvertibleSheaf.tensorProductCongrLeft α ≪≫ InvertibleSheaf.tensorProductCongrRight β

/-- Tensor products of isomorphisms of line bundles respect composition. -/
theorem tensorIso_trans {X : Scheme.{u}} {L L' L'' K K' K'' : InvertibleSheaf X}
    (α : L ≅ L') (α' : L' ≅ L'') (β : K ≅ K') (β' : K' ≅ K'') :
    tensorIso (α ≪≫ α') (β ≪≫ β') = tensorIso α β ≪≫ tensorIso α' β' := by
  unfold tensorIso
  rw [InvertibleSheaf.tensorProductCongrLeft_trans, InvertibleSheaf.tensorProductCongrRight_trans,
    Iso.trans_assoc, Iso.trans_assoc,
    ← Iso.trans_assoc (InvertibleSheaf.tensorProductCongrLeft α'),
    InvertibleSheaf.tensorProductCongrLeft_trans_tensorProductCongrRight, Iso.trans_assoc]

/-- The pullback of tensor products is natural in both factors. -/
theorem pullback_tensorIso {X X' : Scheme.{u}} (f : X ⟶ X') {L L' K K' : InvertibleSheaf X'}
    (α : L ≅ L') (β : K ≅ K') :
    (InvertibleSheaf.pullback f).mapIso (tensorIso α β) ≪≫
        InvertibleSheaf.pullbackTensorProductIso f L' K' =
      InvertibleSheaf.pullbackTensorProductIso f L K ≪≫
        tensorIso ((InvertibleSheaf.pullback f).mapIso α)
          ((InvertibleSheaf.pullback f).mapIso β) := by
  apply Iso.ext
  simp only [tensorIso, Functor.mapIso_trans, Iso.trans_hom, Category.assoc, Functor.mapIso_hom]
  rw [InvertibleSheaf.pullbackTensorProductIso_hom_naturality_right,
    InvertibleSheaf.pullbackTensorProductIso_hom_naturality_left_assoc]

/-- Tensor products of isomorphisms along composable maps compose. -/
theorem tensor_comp {C₁ C₂ C₃ : Scheme.{u}} (u₁ : C₁ ⟶ C₂) (u₂ : C₂ ⟶ C₃) (k : C₁ ⟶ C₃)
    (hk : k = u₁ ≫ u₂) {L₁ K₁ : InvertibleSheaf C₁} {L₂ K₂ : InvertibleSheaf C₂}
    {L₃ K₃ : InvertibleSheaf C₃} (α₁ : (InvertibleSheaf.pullback u₁).obj L₂ ≅ L₁)
    (β₁ : (InvertibleSheaf.pullback u₁).obj K₂ ≅ K₁)
    (α₂ : (InvertibleSheaf.pullback u₂).obj L₃ ≅ L₂)
    (β₂ : (InvertibleSheaf.pullback u₂).obj K₃ ≅ K₂)
    (α : (InvertibleSheaf.pullback k).obj L₃ ≅ L₁) (β : (InvertibleSheaf.pullback k).obj K₃ ≅ K₁)
    (hα : α = eqToIso (congrArg (fun k => (InvertibleSheaf.pullback k).obj L₃) hk) ≪≫
      ((InvertibleSheaf.pullbackComp u₁ u₂).app L₃).symm ≪≫
        (InvertibleSheaf.pullback u₁).mapIso α₂ ≪≫ α₁)
    (hβ : β = eqToIso (congrArg (fun k => (InvertibleSheaf.pullback k).obj K₃) hk) ≪≫
      ((InvertibleSheaf.pullbackComp u₁ u₂).app K₃).symm ≪≫
        (InvertibleSheaf.pullback u₁).mapIso β₂ ≪≫ β₁) :
    InvertibleSheaf.pullbackTensorProductIso k L₃ K₃ ≪≫ tensorIso α β =
      eqToIso (congrArg (fun k => (InvertibleSheaf.pullback k).obj (L₃.tensorProduct K₃)) hk) ≪≫
        ((InvertibleSheaf.pullbackComp u₁ u₂).app (L₃.tensorProduct K₃)).symm ≪≫
          (InvertibleSheaf.pullback u₁).mapIso
            (InvertibleSheaf.pullbackTensorProductIso u₂ L₃ K₃ ≪≫ tensorIso α₂ β₂) ≪≫
              InvertibleSheaf.pullbackTensorProductIso u₁ L₂ K₂ ≪≫ tensorIso α₁ β₁ := by
  subst hk hα hβ
  have h : (InvertibleSheaf.pullback u₁).mapIso
        (InvertibleSheaf.pullbackTensorProductIso u₂ L₃ K₃) ≪≫
      InvertibleSheaf.pullbackTensorProductIso u₁ _ _ ≪≫
        tensorIso ((InvertibleSheaf.pullbackComp u₁ u₂).app L₃)
          ((InvertibleSheaf.pullbackComp u₁ u₂).app K₃) =
      (InvertibleSheaf.pullbackComp u₁ u₂).app (L₃.tensorProduct K₃) ≪≫
        InvertibleSheaf.pullbackTensorProductIso (u₁ ≫ u₂) L₃ K₃ :=
    Iso.ext (InvertibleSheaf.pullbackTensorProductIso_comp u₁ u₂ L₃ K₃)
  have h' : InvertibleSheaf.pullbackTensorProductIso (u₁ ≫ u₂) L₃ K₃ =
      ((InvertibleSheaf.pullbackComp u₁ u₂).app (L₃.tensorProduct K₃)).symm ≪≫
        (InvertibleSheaf.pullback u₁).mapIso
          (InvertibleSheaf.pullbackTensorProductIso u₂ L₃ K₃) ≪≫
        InvertibleSheaf.pullbackTensorProductIso u₁ _ _ ≪≫
        tensorIso ((InvertibleSheaf.pullbackComp u₁ u₂).app L₃)
          ((InvertibleSheaf.pullbackComp u₁ u₂).app K₃) := by
    rw [h, Iso.symm_self_id_assoc]
  rw [h', eqToIso_refl, eqToIso_refl, eqToIso_refl, Iso.refl_trans, Iso.refl_trans, Iso.refl_trans]
  simp only [Iso.trans_assoc, ← tensorIso_trans, Iso.self_symm_id_assoc]
  rw [tensorIso_trans, Functor.mapIso_trans, Iso.trans_assoc,
    ← Iso.trans_assoc ((InvertibleSheaf.pullback u₁).mapIso (tensorIso α₂ β₂)),
    pullback_tensorIso, Iso.trans_assoc]

/-- The tensor product of two systems of line bundles. -/
def tensor (L K : MarkedLineSystem Y n) : MarkedLineSystem Y n where
  sheaf S x := (L.sheaf S x).tensorProduct (K.sheaf S x)
  iso c := InvertibleSheaf.pullbackTensorProductIso c.hom _ _ ≪≫ tensorIso (L.iso c) (K.iso c)
  iso_id y := by
    have key : ∀ {C : Scheme.{u}} (k : C ⟶ C) (hk : k = 𝟙 C) (M N : InvertibleSheaf C)
        (α : (InvertibleSheaf.pullback k).obj M ≅ M) (β : (InvertibleSheaf.pullback k).obj N ≅ N)
        (_ : α = eqToIso (congrArg (fun k => (InvertibleSheaf.pullback k).obj M) hk) ≪≫
          (InvertibleSheaf.pullbackId _).app M)
        (_ : β = eqToIso (congrArg (fun k => (InvertibleSheaf.pullback k).obj N) hk) ≪≫
          (InvertibleSheaf.pullbackId _).app N),
        InvertibleSheaf.pullbackTensorProductIso k M N ≪≫ tensorIso α β =
          eqToIso (congrArg (fun k => (InvertibleSheaf.pullback k).obj (M.tensorProduct N)) hk) ≪≫
            (InvertibleSheaf.pullbackId _).app (M.tensorProduct N) := by
      intro C k hk M N α β hα hβ
      subst hk hα hβ
      rw [eqToIso_refl, eqToIso_refl, eqToIso_refl, Iso.refl_trans, Iso.refl_trans, Iso.refl_trans]
      exact Iso.ext (InvertibleSheaf.pullbackTensorProductIso_id M N)
    exact key _ (MarkedCartesianMap.id_hom y) _ _ _ _ (L.iso_id y) (K.iso_id y)
  iso_comp c₁ c₂ := tensor_comp _ _ _ (MarkedCartesianMap.comp_hom c₁ c₂) _ _ _ _ _ _
    (L.iso_comp c₁ c₂) (K.iso_comp c₁ c₂)

/-- Tensor powers of isomorphisms respect composition. -/
theorem tensorPowMapIso_trans {C : Type*} [Category C] [MonoidalCategory C] {X X' X'' : C}
    (e : X ≅ X') (e' : X' ≅ X'') (r : ℕ) :
    TauCeti.tensorPowMapIso (e ≪≫ e') r =
      TauCeti.tensorPowMapIso e r ≪≫ TauCeti.tensorPowMapIso e' r := by
  apply Iso.ext
  simp only [TauCeti.tensorPowMapIso_hom, Iso.trans_hom, TauCeti.tensorPowMap_comp]

/-- The tensor powers of a system of line bundles. -/
def power (L : MarkedLineSystem Y n) (r : ℕ) : MarkedLineSystem Y n where
  sheaf S x := TauCeti.tensorPow (L.sheaf S x) r
  iso c := (InvertibleSheaf.pullback c.hom).mapTensorPowIso _ r ≪≫
    TauCeti.tensorPowMapIso (L.iso c) r
  iso_id y := by
    have key : ∀ {C : Scheme.{u}} (k : C ⟶ C) (hk : k = 𝟙 C) (M : InvertibleSheaf C)
        (α : (InvertibleSheaf.pullback k).obj M ≅ M)
        (_ : α = eqToIso (congrArg (fun k => (InvertibleSheaf.pullback k).obj M) hk) ≪≫
          (InvertibleSheaf.pullbackId _).app M),
        (InvertibleSheaf.pullback k).mapTensorPowIso M r ≪≫ TauCeti.tensorPowMapIso α r =
          eqToIso (congrArg (fun k => (InvertibleSheaf.pullback k).obj (TauCeti.tensorPow M r)) hk) ≪≫
            (InvertibleSheaf.pullbackId _).app (TauCeti.tensorPow M r) := by
      intro C k hk M α hα
      subst hk hα
      rw [eqToIso_refl, eqToIso_refl, Iso.refl_trans, Iso.refl_trans]
      exact (InvertibleSheaf.pullbackId_app_tensorPow M r).symm
    exact key _ (MarkedCartesianMap.id_hom y) _ _ (L.iso_id y)
  iso_comp c₁ c₂ := by
    have key : ∀ {C₁ C₂ C₃ : Scheme.{u}} (u₁ : C₁ ⟶ C₂) (u₂ : C₂ ⟶ C₃) (k : C₁ ⟶ C₃)
        (hk : k = u₁ ≫ u₂) {L₁ : InvertibleSheaf C₁} {L₂ : InvertibleSheaf C₂}
        {L₃ : InvertibleSheaf C₃} (α₁ : (InvertibleSheaf.pullback u₁).obj L₂ ≅ L₁)
        (α₂ : (InvertibleSheaf.pullback u₂).obj L₃ ≅ L₂)
        (α : (InvertibleSheaf.pullback k).obj L₃ ≅ L₁)
        (_ : α = eqToIso (congrArg (fun k => (InvertibleSheaf.pullback k).obj L₃) hk) ≪≫
          ((InvertibleSheaf.pullbackComp u₁ u₂).app L₃).symm ≪≫
            (InvertibleSheaf.pullback u₁).mapIso α₂ ≪≫ α₁),
        (InvertibleSheaf.pullback k).mapTensorPowIso L₃ r ≪≫ TauCeti.tensorPowMapIso α r =
          eqToIso (congrArg (fun k => (InvertibleSheaf.pullback k).obj (TauCeti.tensorPow L₃ r)) hk) ≪≫
            ((InvertibleSheaf.pullbackComp u₁ u₂).app (TauCeti.tensorPow L₃ r)).symm ≪≫
              (InvertibleSheaf.pullback u₁).mapIso
                ((InvertibleSheaf.pullback u₂).mapTensorPowIso L₃ r ≪≫
                  TauCeti.tensorPowMapIso α₂ r) ≪≫
                (InvertibleSheaf.pullback u₁).mapTensorPowIso L₂ r ≪≫
                  TauCeti.tensorPowMapIso α₁ r := by
      intro C₁ C₂ C₃ u₁ u₂ k hk L₁ L₂ L₃ α₁ α₂ α hα
      subst hk hα
      have h := InvertibleSheaf.pullbackComp_app_tensorPow_trans_mapTensorPowIso u₁ u₂ L₃ r
      have h' : (InvertibleSheaf.pullback (u₁ ≫ u₂)).mapTensorPowIso L₃ r =
          ((InvertibleSheaf.pullbackComp u₁ u₂).app (TauCeti.tensorPow L₃ r)).symm ≪≫
            (InvertibleSheaf.pullback u₁).mapIso
              ((InvertibleSheaf.pullback u₂).mapTensorPowIso L₃ r) ≪≫
            (InvertibleSheaf.pullback u₁).mapTensorPowIso
              ((InvertibleSheaf.pullback u₂).obj L₃) r ≪≫
            TauCeti.tensorPowMapIso ((InvertibleSheaf.pullbackComp u₁ u₂).app L₃) r := by
        rw [← h, Iso.symm_self_id_assoc]
      rw [h', eqToIso_refl, eqToIso_refl, Iso.refl_trans, Iso.refl_trans]
      simp only [Iso.trans_assoc, ← tensorPowMapIso_trans, Iso.self_symm_id_assoc]
      rw [tensorPowMapIso_trans, Functor.mapIso_trans, Iso.trans_assoc,
        ← Iso.trans_assoc ((InvertibleSheaf.pullback u₁).mapIso (TauCeti.tensorPowMapIso α₂ r)),
        Functor.mapTensorPowIso_naturality, Iso.trans_assoc]
    exact key _ _ _ (MarkedCartesianMap.comp_hom c₁ c₂) _ _ _ (L.iso_comp c₁ c₂)

/-- The system of polarizing line bundles of a polarization of stable maps. -/
def ofPolarization {H : InvertibleSheaf Y.left}
    {hH : ∀ (K : Type u) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ B),
      letI : (Limits.pullback Y.hom s).Over (Spec (.of K)) := ⟨Limits.pullback.snd Y.hom s⟩
      HodgeAtoms.IsVeryAmple K (Limits.pullback Y.hom s)
        ((InvertibleSheaf.pullback (Limits.pullback.fst Y.hom s)).obj H)}
    {d : ℕ} {hd : 3 ≤ 3 * d + n} (pol : StableMapPolarizationData Y H hH n d hd) :
    MarkedLineSystem Y n where
  sheaf := pol.sheaf
  iso {S T a y x} c := pol.pullbackIso a y x c.hom c.square c.marking c.target
  iso_id {S} y := by
    have key : ∀ (k : y.of.obj.curve.total ⟶ y.of.obj.curve.total) (hk : k = 𝟙 _)
        (h₁ : IsPullback k y.of.obj.curve.toBase y.of.obj.curve.toBase (𝟙 S : S ⟶ S).left)
        (h₂ : ∀ i : Fin n, y.of.obj.curve.marking i ≫ k =
          (𝟙 S : S ⟶ S).left ≫ y.of.obj.curve.marking i)
        (h₃ : k ≫ (y.of.obj.map ≫ pullback.fst _ _) = y.of.obj.map ≫ pullback.fst _ _),
        pol.pullbackIso (𝟙 S) y y k h₁ h₂ h₃ =
          eqToIso (congrArg (fun k => (InvertibleSheaf.pullback k).obj (pol.sheaf S y)) hk) ≪≫
            (InvertibleSheaf.pullbackId _).app (pol.sheaf S y) := by
      intro k hk h₁ h₂ h₃
      subst hk
      rw [eqToIso_refl, Iso.refl_trans]
      exact pol.pullbackIso_id S y h₁ h₂ h₃
    exact key _ (MarkedCartesianMap.id_hom y) _ _ _
  iso_comp {R S T a₁ a₂ z y x} c₁ c₂ := by
    have key : ∀ (k : z.of.obj.curve.total ⟶ x.of.obj.curve.total) (hk : k = c₁.hom ≫ c₂.hom)
        (h₁ : IsPullback k z.of.obj.curve.toBase x.of.obj.curve.toBase (a₁ ≫ a₂).left)
        (h₂ : ∀ i : Fin n, z.of.obj.curve.marking i ≫ k =
          (a₁ ≫ a₂).left ≫ x.of.obj.curve.marking i)
        (h₃ : k ≫ (x.of.obj.map ≫ pullback.fst _ _) = z.of.obj.map ≫ pullback.fst _ _),
        pol.pullbackIso (a₁ ≫ a₂) z x k h₁ h₂ h₃ =
          eqToIso (congrArg (fun k => (InvertibleSheaf.pullback k).obj (pol.sheaf T x)) hk) ≪≫
            ((InvertibleSheaf.pullbackComp c₁.hom c₂.hom).app (pol.sheaf T x)).symm ≪≫
              (InvertibleSheaf.pullback c₁.hom).mapIso
                (pol.pullbackIso a₂ y x c₂.hom c₂.square c₂.marking c₂.target) ≪≫
                pol.pullbackIso a₁ z y c₁.hom c₁.square c₁.marking c₁.target := by
      intro k hk h₁ h₂ h₃
      subst hk
      rw [eqToIso_refl, Iso.refl_trans]
      exact pol.pullbackIso_comp a₁ a₂ z y x c₁.hom c₂.hom _ _ _ _ _ _ h₁ h₂ h₃
    exact key _ (MarkedCartesianMap.comp_hom c₁ c₂) _ _ _

/-- The map of modules underlying the isomorphism along a cartesian map. -/
def moduleMap (L : MarkedLineSystem Y n) {S T : Over B} {a : S ⟶ T}
    {y : MarkedMapObject Y.hom S.hom n} {x : MarkedMapObject Y.hom T.hom n}
    (c : MarkedCartesianMap a y x) :
    (Scheme.Modules.pullback c.hom).obj (L.sheaf T x).obj ⟶ (L.sheaf S y).obj :=
  (L.iso c).hom.hom

/-- The map of modules along a cartesian map is an isomorphism. -/
instance isIso_moduleMap (L : MarkedLineSystem Y n) {S T : Over B} {a : S ⟶ T}
    {y : MarkedMapObject Y.hom S.hom n} {x : MarkedMapObject Y.hom T.hom n}
    (c : MarkedCartesianMap a y x) : IsIso (L.moduleMap c) :=
  inferInstanceAs (IsIso ((SheafOfModules.isInvertible _).ι.map (L.iso c).hom))

/-- The map of modules along the identity is the identity comparison. -/
theorem moduleMap_id (L : MarkedLineSystem Y n) {S : Over B} (y : MarkedMapObject Y.hom S.hom n) :
    L.moduleMap (MarkedCartesianMap.id y) =
      (Scheme.Modules.pullbackCongr (MarkedCartesianMap.id_hom y)).hom.app (L.sheaf S y).obj ≫
        (Scheme.Modules.pullbackId _).hom.app (L.sheaf S y).obj := by
  have key : ∀ {C : Scheme.{u}} (k : C ⟶ C) (hk : k = 𝟙 C) (M : InvertibleSheaf C)
      (α : (InvertibleSheaf.pullback k).obj M ≅ M)
      (_ : α = eqToIso (congrArg (fun k => (InvertibleSheaf.pullback k).obj M) hk) ≪≫
        (InvertibleSheaf.pullbackId _).app M),
      α.hom.hom = (Scheme.Modules.pullbackCongr hk).hom.app M.obj ≫
        (Scheme.Modules.pullbackId _).hom.app M.obj := by
    intro C k hk M α hα
    subst hk hα
    have h1 : (Scheme.Modules.pullbackCongr (rfl : 𝟙 C = 𝟙 C)).hom.app M.obj = 𝟙 _ := by
      simp [Scheme.Modules.pullbackCongr]
    rw [h1, Category.id_comp, eqToIso_refl, Iso.refl_trans, Iso.app_hom,
      InvertibleSheaf.pullbackId_hom_app_hom]
    exact Category.id_comp _
  exact key _ _ _ _ (L.iso_id y)

/-- The map of modules along a composite is the composite of the maps of modules. -/
theorem moduleMap_comp (L : MarkedLineSystem Y n) {R S T : Over B} {a₁ : R ⟶ S} {a₂ : S ⟶ T}
    {z : MarkedMapObject Y.hom R.hom n} {y : MarkedMapObject Y.hom S.hom n}
    {x : MarkedMapObject Y.hom T.hom n} (c₁ : MarkedCartesianMap a₁ z y)
    (c₂ : MarkedCartesianMap a₂ y x) :
    L.moduleMap (c₁.comp c₂) =
      (Scheme.Modules.pullbackCongr (MarkedCartesianMap.comp_hom c₁ c₂)).hom.app
          (L.sheaf T x).obj ≫
        (Scheme.Modules.pullbackComp c₁.hom c₂.hom).inv.app (L.sheaf T x).obj ≫
          (Scheme.Modules.pullback c₁.hom).map (L.moduleMap c₂) ≫ L.moduleMap c₁ := by
  have key : ∀ {C₁ C₂ C₃ : Scheme.{u}} (u₁ : C₁ ⟶ C₂) (u₂ : C₂ ⟶ C₃) (k : C₁ ⟶ C₃)
      (hk : k = u₁ ≫ u₂) {L₁ : InvertibleSheaf C₁} {L₂ : InvertibleSheaf C₂}
      {L₃ : InvertibleSheaf C₃} (α₁ : (InvertibleSheaf.pullback u₁).obj L₂ ≅ L₁)
      (α₂ : (InvertibleSheaf.pullback u₂).obj L₃ ≅ L₂)
      (α : (InvertibleSheaf.pullback k).obj L₃ ≅ L₁)
      (_ : α = eqToIso (congrArg (fun k => (InvertibleSheaf.pullback k).obj L₃) hk) ≪≫
        ((InvertibleSheaf.pullbackComp u₁ u₂).app L₃).symm ≪≫
          (InvertibleSheaf.pullback u₁).mapIso α₂ ≪≫ α₁),
      α.hom.hom = (Scheme.Modules.pullbackCongr hk).hom.app L₃.obj ≫
        (Scheme.Modules.pullbackComp u₁ u₂).inv.app L₃.obj ≫
          (Scheme.Modules.pullback u₁).map α₂.hom.hom ≫ α₁.hom.hom := by
    intro C₁ C₂ C₃ u₁ u₂ k hk L₁ L₂ L₃ α₁ α₂ α hα
    subst hk hα
    have h1 : (Scheme.Modules.pullbackCongr (rfl : u₁ ≫ u₂ = u₁ ≫ u₂)).hom.app L₃.obj = 𝟙 _ := by
      simp [Scheme.Modules.pullbackCongr]
    rw [h1, Category.id_comp, eqToIso_refl, Iso.refl_trans]
    simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Iso.app_inv,
      ObjectProperty.FullSubcategory.comp_hom, InvertibleSheaf.pullbackComp_inv_app_hom,
      InvertibleSheaf.pullback_map, Category.assoc]
    rfl
  exact key _ _ _ _ _ _ _ (L.iso_comp c₁ c₂)

end MarkedLineSystem
end HodgeAtoms.Stack
