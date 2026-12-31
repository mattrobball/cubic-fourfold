module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.quotient_transport_public.conormalQuotientScalarModel
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_atlas

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.scalarExtensionData
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.push.marked
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_scaling
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_transport_public.normalActionScalarCoordinate.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_pointed_action_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_cone_pointed_action_pullback_private.helpers_0
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.scalar_action.composite_app

public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans Bicategory
open HodgeAtoms.Cones

namespace HodgeAtoms.Stack.CotangentLocal

open CategoryTheory.Pseudofunctor.CoGrothendieck
open scoped MonObj CartesianMonoidalCategory

set_option backward.isDefEq.respectTransparency false in
def quotientScalarCarrierLaws {S B : Scheme.{0}} {Z : StackInGroupoids.{0}}
    {πZ : StackInGroupoids.Hom Z (schemeStack B)}
    {D : Type*} [Category* D] {P : Z.toSchPseudofunctor.CoGrothendieck ⥤ D}
    (h : B ⟶ S)
    (A : PointedContractingA1Action (schemeStack B) Z πZ (schemeStackMap h))
    (v : ∀ (x : Z.toSchPseudofunctor.CoGrothendieck) (s : Γ(x.base, ⊤)),
        P.obj x ⟶ P.obj ⟨x.base, (A.m x.base s).obj x.fiber⟩) : Prop :=
      (∀ x, v x 1 = P.map ((Pseudofunctor.CoGrothendieck.ι Z.toSchPseudofunctor x.base).map
        ((A.unitIso x.base).hom.app x.fiber))) ∧
      (∀ x s t, v x (s * t) ≫ P.map ((Pseudofunctor.CoGrothendieck.ι Z.toSchPseudofunctor x.base).map
          ((A.assocIso x.base s t).hom.app x.fiber)) =
        v x t ≫ v ⟨x.base, (A.m x.base t).obj x.fiber⟩ s)

set_option backward.isDefEq.respectTransparency false in
theorem scalarExtensionUnitsNat {S B : Scheme.{0}} {Z : StackInGroupoids.{0}}
    {πZ : StackInGroupoids.Hom Z (schemeStack B)}
    {D : Type*} [Category* D] {P : Z.toSchPseudofunctor.CoGrothendieck ⥤ D}
    (E : ScalarExtensionData Z πZ P) (h : B ⟶ S)
    (A : PointedContractingA1Action (schemeStack B) Z πZ (schemeStackMap h))
    (eta : ∀ d : (actionDomain (schemeStack B) Z πZ (schemeStackMap h)).CoGrothendieck,
      (A.action.app ⟨op d.base⟩).toFunctor.obj d.fiber ≅
        E.m ((Pseudofunctor.CoGrothendieck.map (TauCeti.Stack.twoFiberProduct.snd.{1, 0}
          (TauCeti.Stack.twoFiberProduct.snd.{1, 0}
            (schemeStackMap (AffineSpace PUnit.{1} S ↘ S)) (schemeStackMap h)) πZ)).obj d)
          (normalActionScalarCoordinate πZ (schemeStackMap h) d))
    (heta : ∀ {d' d : (actionDomain (schemeStack B) Z πZ (schemeStackMap h)).CoGrothendieck}
      (k : d' ⟶ d)
      (hk : ((Pseudofunctor.CoGrothendieck.map (TauCeti.Stack.twoFiberProduct.snd.{1, 0}
          (TauCeti.Stack.twoFiberProduct.snd.{1, 0}
            (schemeStackMap (AffineSpace PUnit.{1} S ↘ S)) (schemeStackMap h)) πZ)).map k).base.appTop
          (normalActionScalarCoordinate πZ (schemeStackMap h) d) =
        normalActionScalarCoordinate πZ (schemeStackMap h) d'),
      (Pseudofunctor.CoGrothendieck.map A.action).map k ≫
          (Pseudofunctor.CoGrothendieck.ι Z.toSchPseudofunctor d.base).map (eta d).hom =
        (Pseudofunctor.CoGrothendieck.ι Z.toSchPseudofunctor d'.base).map (eta d').hom ≫
          E.M ((Pseudofunctor.CoGrothendieck.map (TauCeti.Stack.twoFiberProduct.snd.{1, 0}
            (TauCeti.Stack.twoFiberProduct.snd.{1, 0}
              (schemeStackMap (AffineSpace PUnit.{1} S ↘ S)) (schemeStackMap h)) πZ)).map k)
            (normalActionScalarCoordinate πZ (schemeStackMap h) d)
            (normalActionScalarCoordinate πZ (schemeStackMap h) d') hk)
    (theta : ∀ (T : Scheme.{0}) (s : Γ(T, ⊤)) (z : Z.toSchPseudofunctor.obj ⟨op T⟩),
      (A.action.app ⟨op T⟩).toFunctor.obj ((scalarSectionOnTest πZ (schemeStackMap h) T s).obj z) ≅
        E.m ⟨T, z⟩ s)
    (htheta : ∀ (T : Scheme.{0}) (s : Γ(T, ⊤)) (z : Z.toSchPseudofunctor.obj ⟨op T⟩),
      ∃ e, (theta T s z).hom =
        (eta ⟨T, (scalarSectionOnTest πZ (schemeStackMap h) T s).obj z⟩).hom ≫ eqToHom e)
    (v : ∀ (x : Z.toSchPseudofunctor.CoGrothendieck) (s : Γ(x.base, ⊤)),
        P.obj x ⟶ P.obj ⟨x.base, (A.m x.base s).obj x.fiber⟩)
    (hvdef : ∀ (x : Z.toSchPseudofunctor.CoGrothendieck) (s : Γ(x.base, ⊤)),
      v x s = E.unit x s ≫ P.map ((Pseudofunctor.CoGrothendieck.ι Z.toSchPseudofunctor x.base).map
        (theta x.base s x.fiber).inv)) :
      (∀ x s, ∃ f : E.m x s ⟶ (A.m x.base s).obj x.fiber,
        v x s = E.unit x s ≫ P.map ((Pseudofunctor.CoGrothendieck.ι Z.toSchPseudofunctor x.base).map f)) ∧
      (∀ {x y : Z.toSchPseudofunctor.CoGrothendieck} (k : x ⟶ y) (s : Γ(y.base, ⊤)),
        P.map k ≫ v y s = v x (k.base.appTop s) ≫ P.map (normalActionScaledArrow A k s)) := by
  let ιZ := fun (T : Scheme.{0}) => Pseudofunctor.CoGrothendieck.ι Z.toSchPseudofunctor T
  let AD := actionDomain (schemeStack B) Z πZ (schemeStackMap h)
  let σ := TauCeti.Stack.twoFiberProduct.snd.{1, 0}
    (TauCeti.Stack.twoFiberProduct.snd.{1, 0}
      (schemeStackMap (AffineSpace PUnit.{1} S ↘ S)) (schemeStackMap h)) πZ
  refine ⟨?_, ?_⟩
  · intro x s
    exact ⟨(theta x.base s x.fiber).inv, hvdef x s⟩
  · have hc : ∀ (T : Scheme.{0}) (r : Γ(T, ⊤)) (z : Z.toSchPseudofunctor.obj ⟨op T⟩),
        normalActionScalarCoordinate πZ (schemeStackMap h)
          (⟨T, (scalarSectionOnTest πZ (schemeStackMap h) T r).obj z⟩ : AD.CoGrothendieck) = r := by
      intro T r z
      rw [normalActionScalarCoordinate_eq]
      exact AffineSpace.homOfVector_appTop_coord _ _ _
    have EM_congr : ∀ {z' z : Z.toSchPseudofunctor.CoGrothendieck}
        {p q : z' ⟶ z}, p = q →
        ∀ (r : Γ(z.base, ⊤)) (u : Γ(z'.base, ⊤))
          (h1 : p.base.appTop r = u) (h2 : q.base.appTop r = u),
          E.M p r u h1 = E.M q r u h2 := by
      intro z' z p q hpq r u h1 h2
      subst hpq
      exact congrArg (fun hh => E.M p r u hh) (Subsingleton.elim h1 h2)
    have M_transport : ∀ {z' z : Z.toSchPseudofunctor.CoGrothendieck} (r : z' ⟶ z)
        (cy s' : Γ(z.base, ⊤)) (hcy : cy = s')
        (cx t' : Γ(z'.base, ⊤)) (hcx : cx = t')
        (hk0 : r.base.appTop cy = cx) (hl : r.base.appTop s' = t')
        (ex : (ιZ z'.base).obj (E.m z' cx) = (ιZ z'.base).obj (E.m z' t'))
        (ey : (ιZ z.base).obj (E.m z cy) = (ιZ z.base).obj (E.m z s')),
        eqToHom ex ≫ E.M r s' t' hl = E.M r cy cx hk0 ≫ eqToHom ey := by
      intro z' z r cy s' hcy cx t' hcx hk0 hl ex ey
      subst hcy
      subst hcx
      rw [Subsingleton.elim hk0 hl]
      rw [Subsingleton.elim ex rfl, Subsingleton.elim ey rfl]
      simp
    intro x y k s
    let t := k.base.appTop s
    let d0 : AD.CoGrothendieck :=
      ⟨x.base, (scalarSectionOnTest πZ (schemeStackMap h) x.base t).obj x.fiber⟩
    let d1 : AD.CoGrothendieck :=
      ⟨y.base, (scalarSectionOnTest πZ (schemeStackMap h) y.base s).obj y.fiber⟩
    obtain ⟨κ, hκsnd, hκact⟩ := normalActionScaledArrow_eq A k s
    have hκsnd' : (Pseudofunctor.CoGrothendieck.map σ).map κ = k := hκsnd
    have hk : ((Pseudofunctor.CoGrothendieck.map σ).map κ).base.appTop
        (normalActionScalarCoordinate πZ (schemeStackMap h) d1) =
        normalActionScalarCoordinate πZ (schemeStackMap h) d0 := by
      rw [hκsnd']
      rw [hc y.base s y.fiber, hc x.base t x.fiber]
      rfl
    have hk' : k.base.appTop (normalActionScalarCoordinate πZ (schemeStackMap h) d1) =
        normalActionScalarCoordinate πZ (schemeStackMap h) d0 := by
      rw [hc y.base s y.fiber, hc x.base t x.fiber]
    have hetaκ := heta κ hk
    rw [hκact] at hetaκ
    rw [EM_congr hκsnd' _ _ hk hk'] at hetaκ
    obtain ⟨e0, he0⟩ := htheta x.base t x.fiber
    obtain ⟨e1, he1⟩ := htheta y.base s y.fiber
    let ex_obj : (ιZ x.base).obj (E.m x (normalActionScalarCoordinate πZ (schemeStackMap h) d0)) =
        (ιZ x.base).obj (E.m x t) := congrArg (ιZ x.base).obj e0
    let ey_obj : (ιZ y.base).obj (E.m y (normalActionScalarCoordinate πZ (schemeStackMap h) d1)) =
        (ιZ y.base).obj (E.m y s) := congrArg (ιZ y.base).obj e1
    let Tx := (ιZ x.base).mapIso (theta x.base t x.fiber)
    let Ty := (ιZ y.base).mapIso (theta y.base s y.fiber)
    have hTx : Tx.hom = (ιZ x.base).map (eta d0).hom ≫ eqToHom ex_obj := by
      change (ιZ x.base).map (theta x.base t x.fiber).hom = _
      rw [he0, CategoryTheory.Functor.map_comp, CategoryTheory.eqToHom_map]
    have hTy : Ty.hom = (ιZ y.base).map (eta d1).hom ≫ eqToHom ey_obj := by
      change (ιZ y.base).map (theta y.base s y.fiber).hom = _
      rw [he1, CategoryTheory.Functor.map_comp, CategoryTheory.eqToHom_map]
    have hM_trans := M_transport k
      (normalActionScalarCoordinate πZ (schemeStackMap h) d1) s
      (hc y.base s y.fiber)
      (normalActionScalarCoordinate πZ (schemeStackMap h) d0) t
      (hc x.base t x.fiber) hk' rfl ex_obj ey_obj
    have hnat_key : Tx.hom ≫ E.M k s t rfl =
        normalActionScaledArrow A k s ≫ Ty.hom := by
      calc
        Tx.hom ≫ E.M k s t rfl
            = ((ιZ x.base).map (eta d0).hom ≫ eqToHom ex_obj) ≫ E.M k s t rfl := by rw [hTx]
        _ = (ιZ x.base).map (eta d0).hom ≫ (eqToHom ex_obj ≫ E.M k s t rfl) := by
              rw [Category.assoc]
        _ = (ιZ x.base).map (eta d0).hom ≫
              (E.M k (normalActionScalarCoordinate πZ (schemeStackMap h) d1)
                (normalActionScalarCoordinate πZ (schemeStackMap h) d0) hk' ≫ eqToHom ey_obj) := by
              rw [hM_trans]
        _ = ((ιZ x.base).map (eta d0).hom ≫
              E.M k (normalActionScalarCoordinate πZ (schemeStackMap h) d1)
                (normalActionScalarCoordinate πZ (schemeStackMap h) d0) hk') ≫ eqToHom ey_obj := by
              rw [Category.assoc]
        _ = (normalActionScaledArrow A k s ≫ (ιZ y.base).map (eta d1).hom) ≫ eqToHom ey_obj := by
              rw [hetaκ]
        _ = normalActionScaledArrow A k s ≫ ((ιZ y.base).map (eta d1).hom ≫ eqToHom ey_obj) := by
              rw [Category.assoc]
        _ = normalActionScaledArrow A k s ≫ Ty.hom := by
              rw [← hTy]
    have hcancel : E.M k s t rfl ≫ Ty.inv = Tx.inv ≫ normalActionScaledArrow A k s := by
      have hleft : Tx.inv ≫ (Tx.hom ≫ (E.M k s t rfl ≫ Ty.inv)) = E.M k s t rfl ≫ Ty.inv := by
        rw [← Category.assoc, Tx.inv_hom_id]
        exact Category.id_comp _
      calc
        E.M k s t rfl ≫ Ty.inv
            = Tx.inv ≫ (Tx.hom ≫ (E.M k s t rfl ≫ Ty.inv)) := hleft.symm
        _ = Tx.inv ≫ ((Tx.hom ≫ E.M k s t rfl) ≫ Ty.inv) := by
              exact congrArg (fun q => Tx.inv ≫ q)
                (Category.assoc Tx.hom (E.M k s t rfl) Ty.inv).symm
        _ = Tx.inv ≫ ((normalActionScaledArrow A k s ≫ Ty.hom) ≫ Ty.inv) := by
              rw [hnat_key]
        _ = Tx.inv ≫ (normalActionScaledArrow A k s ≫ (Ty.hom ≫ Ty.inv)) := by
              exact congrArg (fun q => Tx.inv ≫ q)
                (Category.assoc (normalActionScaledArrow A k s) Ty.hom Ty.inv)
        _ = Tx.inv ≫ normalActionScaledArrow A k s := by
              have hh : Tx.inv ≫ (normalActionScaledArrow A k s ≫ (Ty.hom ≫ Ty.inv)) =
                  Tx.inv ≫ (normalActionScaledArrow A k s ≫ 𝟙 _) := by
                exact congrArg (fun q => Tx.inv ≫ (normalActionScaledArrow A k s ≫ q)) Ty.hom_inv_id
              rw [hh]
              exact congrArg (fun q => Tx.inv ≫ q) (Category.comp_id _)
    calc
      P.map k ≫ v y s
          = P.map k ≫ (E.unit y s ≫ P.map Ty.inv) := by rw [hvdef y s]; rfl
      _ = (P.map k ≫ E.unit y s) ≫ P.map Ty.inv := by rw [Category.assoc]
      _ = (E.unit x t ≫ P.map (E.M k s t rfl)) ≫ P.map Ty.inv := by
            rw [← E.nat k s t rfl]
      _ = E.unit x t ≫ P.map (E.M k s t rfl ≫ Ty.inv) := by
            rw [Category.assoc, ← P.map_comp]
      _ = E.unit x t ≫ P.map (Tx.inv ≫ normalActionScaledArrow A k s) := by
            rw [hcancel]
      _ = E.unit x t ≫ (P.map Tx.inv ≫ P.map (normalActionScaledArrow A k s)) := by
            rw [P.map_comp]
      _ = (E.unit x t ≫ P.map Tx.inv) ≫ P.map (normalActionScaledArrow A k s) := by
            rw [Category.assoc]
      _ = v x t ≫ P.map (normalActionScaledArrow A k s) := by rw [hvdef x t]; rfl

set_option backward.isDefEq.respectTransparency false in
theorem scalarExtensionUnitsScaled {S B : Scheme.{0}} {Z : StackInGroupoids.{0}}
    {πZ : StackInGroupoids.Hom Z (schemeStack B)}
    {D : Type*} [Category* D] {P : Z.toSchPseudofunctor.CoGrothendieck ⥤ D}
    (E : ScalarExtensionData Z πZ P) (h : B ⟶ S)
    (A : PointedContractingA1Action (schemeStack B) Z πZ (schemeStackMap h))
    (eta : ∀ d : (actionDomain (schemeStack B) Z πZ (schemeStackMap h)).CoGrothendieck,
      (A.action.app ⟨op d.base⟩).toFunctor.obj d.fiber ≅
        E.m ((Pseudofunctor.CoGrothendieck.map (TauCeti.Stack.twoFiberProduct.snd.{1, 0}
          (TauCeti.Stack.twoFiberProduct.snd.{1, 0}
            (schemeStackMap (AffineSpace PUnit.{1} S ↘ S)) (schemeStackMap h)) πZ)).obj d)
          (normalActionScalarCoordinate πZ (schemeStackMap h) d))
    (heta : ∀ {d' d : (actionDomain (schemeStack B) Z πZ (schemeStackMap h)).CoGrothendieck}
      (k : d' ⟶ d)
      (hk : ((Pseudofunctor.CoGrothendieck.map (TauCeti.Stack.twoFiberProduct.snd.{1, 0}
          (TauCeti.Stack.twoFiberProduct.snd.{1, 0}
            (schemeStackMap (AffineSpace PUnit.{1} S ↘ S)) (schemeStackMap h)) πZ)).map k).base.appTop
          (normalActionScalarCoordinate πZ (schemeStackMap h) d) =
        normalActionScalarCoordinate πZ (schemeStackMap h) d'),
      (Pseudofunctor.CoGrothendieck.map A.action).map k ≫
          (Pseudofunctor.CoGrothendieck.ι Z.toSchPseudofunctor d.base).map (eta d).hom =
        (Pseudofunctor.CoGrothendieck.ι Z.toSchPseudofunctor d'.base).map (eta d').hom ≫
          E.M ((Pseudofunctor.CoGrothendieck.map (TauCeti.Stack.twoFiberProduct.snd.{1, 0}
            (TauCeti.Stack.twoFiberProduct.snd.{1, 0}
              (schemeStackMap (AffineSpace PUnit.{1} S ↘ S)) (schemeStackMap h)) πZ)).map k)
            (normalActionScalarCoordinate πZ (schemeStackMap h) d)
            (normalActionScalarCoordinate πZ (schemeStackMap h) d') hk)
    (theta : ∀ (T : Scheme.{0}) (s : Γ(T, ⊤)) (z : Z.toSchPseudofunctor.obj ⟨op T⟩),
      (A.action.app ⟨op T⟩).toFunctor.obj ((scalarSectionOnTest πZ (schemeStackMap h) T s).obj z) ≅
        E.m ⟨T, z⟩ s)
    (x : Z.toSchPseudofunctor.CoGrothendieck) (s t : Γ(x.base, ⊤)) :
    normalActionScaledArrow A
      ((Pseudofunctor.CoGrothendieck.ι Z.toSchPseudofunctor x.base).map
        (theta x.base t x.fiber).hom) s =
      (Pseudofunctor.CoGrothendieck.ι Z.toSchPseudofunctor x.base).map
        ((A.m x.base s).map (theta x.base t x.fiber).hom) := by
  let ιT := Pseudofunctor.CoGrothendieck.ι Z.toSchPseudofunctor x.base
  let d0' : (actionDomain (schemeStack B) Z πZ (schemeStackMap h)).CoGrothendieck :=
    ⟨x.base, (scalarSectionOnTest πZ (schemeStackMap h) x.base s).obj
      ((A.m x.base t).obj x.fiber)⟩
  let d1' : (actionDomain (schemeStack B) Z πZ (schemeStackMap h)).CoGrothendieck :=
    ⟨x.base, (scalarSectionOnTest πZ (schemeStackMap h) x.base s).obj (E.m x t)⟩
  have hc : ∀ (T' : Scheme.{0}) (r : Γ(T', ⊤)) (z' : Z.toSchPseudofunctor.obj ⟨op T'⟩),
      normalActionScalarCoordinate πZ (schemeStackMap h)
        (⟨T', (scalarSectionOnTest πZ (schemeStackMap h) T' r).obj z'⟩ :
          (actionDomain (schemeStack B) Z πZ (schemeStackMap h)).CoGrothendieck) = r := by
    intro T' r z'
    rw [normalActionScalarCoordinate_eq]
    exact AffineSpace.homOfVector_appTop_coord _ _ _
  have hproj : ∀ (T' : Scheme.{0}) (r : Γ(T', ⊤))
      {a b : Z.toSchPseudofunctor.obj ⟨op T'⟩} (f : a ⟶ b),
      ((TauCeti.Stack.twoFiberProduct.snd.{1, 0}
        (TauCeti.Stack.twoFiberProduct.snd.{1, 0}
          (schemeStackMap (AffineSpace PUnit.{1} S ↘ S)) (schemeStackMap h)) πZ).app
          ⟨op T'⟩).toFunctor.map
        ((scalarSectionOnTest πZ (schemeStackMap h) T' r).map f) = f := by
    intro T' r a b f
    have hobj : ∀ (z' : Z.toSchPseudofunctor.obj ⟨op T'⟩),
        ((TauCeti.Stack.twoFiberProduct.snd.{1, 0}
          (TauCeti.Stack.twoFiberProduct.snd.{1, 0}
            (schemeStackMap (AffineSpace PUnit.{1} S ↘ S)) (schemeStackMap h)) πZ).app
            ⟨op T'⟩).toFunctor.obj
          ((scalarSectionOnTest πZ (schemeStackMap h) T' r).obj z') = z' :=
      fun z' => scalarSectionOnTest_obj_snd πZ (schemeStackMap h) T' r z'
    have hmap :
        ((TauCeti.Stack.twoFiberProduct.snd.{1, 0}
          (TauCeti.Stack.twoFiberProduct.snd.{1, 0}
            (schemeStackMap (AffineSpace PUnit.{1} S ↘ S)) (schemeStackMap h)) πZ).app
            ⟨op T'⟩).toFunctor.map
          ((scalarSectionOnTest πZ (schemeStackMap h) T' r).map f) =
        eqToHom (hobj a) ≫ f ≫ eqToHom (hobj b).symm :=
      eq_of_heq ((heq_of_eq (scalarSectionOnTest_map_snd πZ (schemeStackMap h) T' r f)).trans
        ((comp_eqToHom_heq f (hobj b).symm).symm.trans
          (eqToHom_comp_heq (f ≫ eqToHom (hobj b).symm) (hobj a)).symm))
    simpa only [hobj, eqToHom_refl, Category.id_comp, Category.comp_id] using hmap
  let xact : (scalarSectionOnTest πZ (schemeStackMap h) x.base s).obj
        ((A.m x.base t).obj x.fiber) ⟶
      (scalarSectionOnTest πZ (schemeStackMap h) x.base s).obj (E.m x t) :=
    (scalarSectionOnTest πZ (schemeStackMap h) x.base s).map (theta x.base t x.fiber).hom
  let κ₂ := (Pseudofunctor.CoGrothendieck.ι
    (actionDomain (schemeStack B) Z πZ (schemeStackMap h)) x.base).map xact
  have hκ₂act : (Pseudofunctor.CoGrothendieck.map A.action).map κ₂ =
      ιT.map ((A.m x.base s).map (theta x.base t x.fiber).hom) := by
    change (Pseudofunctor.CoGrothendieck.map A.action).map
      ((Pseudofunctor.CoGrothendieck.ι
        (actionDomain (schemeStack B) Z πZ (schemeStackMap h)) x.base).map xact) = _
    have hmapι := coGrothendieckMap_map_ι A.action x.base xact
    rw [hmapι]
    rfl
  have hκ₂snd :
      (Pseudofunctor.CoGrothendieck.map (TauCeti.Stack.twoFiberProduct.snd.{1, 0}
        (TauCeti.Stack.twoFiberProduct.snd.{1, 0}
          (schemeStackMap (AffineSpace PUnit.{1} S ↘ S)) (schemeStackMap h)) πZ)).map κ₂ =
      ιT.map (theta x.base t x.fiber).hom := by
    change (Pseudofunctor.CoGrothendieck.map (TauCeti.Stack.twoFiberProduct.snd.{1, 0}
        (TauCeti.Stack.twoFiberProduct.snd.{1, 0}
          (schemeStackMap (AffineSpace PUnit.{1} S ↘ S)) (schemeStackMap h)) πZ)).map
        ((Pseudofunctor.CoGrothendieck.ι
          (TauCeti.Stack.twoFiberProduct.{1, 0}
            (TauCeti.Stack.twoFiberProduct.snd.{1, 0}
              (schemeStackMap (AffineSpace PUnit.{1} S ↘ S)) (schemeStackMap h)) πZ) x.base).map
          xact) =
      ιT.map (theta x.base t x.fiber).hom
    have hmapι := coGrothendieckMap_map_ι
      (TauCeti.Stack.twoFiberProduct.snd.{1, 0}
        (TauCeti.Stack.twoFiberProduct.snd.{1, 0}
          (schemeStackMap (AffineSpace PUnit.{1} S ↘ S)) (schemeStackMap h)) πZ) x.base xact
    rw [hmapι]
    change ιT.map
        (((TauCeti.Stack.twoFiberProduct.snd.{1, 0}
          (TauCeti.Stack.twoFiberProduct.snd.{1, 0}
            (schemeStackMap (AffineSpace PUnit.{1} S ↘ S)) (schemeStackMap h)) πZ).app
            ⟨op x.base⟩).toFunctor.map xact) =
      ιT.map (theta x.base t x.fiber).hom
    rw [hproj x.base s (theta x.base t x.fiber).hom]
  obtain ⟨κ₁, hκ₁snd, hκ₁act⟩ :=
    normalActionScaledArrow_eq A (ιT.map (theta x.base t x.fiber).hom) s
  have hk₁ :
      ((Pseudofunctor.CoGrothendieck.map (TauCeti.Stack.twoFiberProduct.snd.{1, 0}
        (TauCeti.Stack.twoFiberProduct.snd.{1, 0}
          (schemeStackMap (AffineSpace PUnit.{1} S ↘ S)) (schemeStackMap h)) πZ)).map κ₁).base.appTop
        (normalActionScalarCoordinate πZ (schemeStackMap h) d1') =
      normalActionScalarCoordinate πZ (schemeStackMap h) d0' := by
    rw [hκ₁snd, hc x.base s (E.m x t), hc x.base s ((A.m x.base t).obj x.fiber)]
    change (ιT.map (theta x.base t x.fiber).hom).base.appTop s = s
    rw [Pseudofunctor.CoGrothendieck.ι_map_base]
    rfl
  have hk₂ :
      ((Pseudofunctor.CoGrothendieck.map (TauCeti.Stack.twoFiberProduct.snd.{1, 0}
        (TauCeti.Stack.twoFiberProduct.snd.{1, 0}
          (schemeStackMap (AffineSpace PUnit.{1} S ↘ S)) (schemeStackMap h)) πZ)).map κ₂).base.appTop
        (normalActionScalarCoordinate πZ (schemeStackMap h) d1') =
      normalActionScalarCoordinate πZ (schemeStackMap h) d0' := by
    rw [hκ₂snd, hc x.base s (E.m x t), hc x.base s ((A.m x.base t).obj x.fiber)]
    change (ιT.map (theta x.base t x.fiber).hom).base.appTop s = s
    rw [Pseudofunctor.CoGrothendieck.ι_map_base]
    rfl
  have EM_congr : ∀ {z' z : Z.toSchPseudofunctor.CoGrothendieck}
      {p q : z' ⟶ z}, p = q →
      ∀ (r : Γ(z.base, ⊤)) (u : Γ(z'.base, ⊤))
        (h1 : p.base.appTop r = u) (h2 : q.base.appTop r = u),
        E.M p r u h1 = E.M q r u h2 := by
    intro z' z p q hpq r u h1 h2
    subst hpq
    exact congrArg (fun hh => E.M p r u hh) (Subsingleton.elim h1 h2)
  have hEM_eq :
      E.M ((Pseudofunctor.CoGrothendieck.map (TauCeti.Stack.twoFiberProduct.snd.{1, 0}
          (TauCeti.Stack.twoFiberProduct.snd.{1, 0}
            (schemeStackMap (AffineSpace PUnit.{1} S ↘ S)) (schemeStackMap h)) πZ)).map κ₁)
          (normalActionScalarCoordinate πZ (schemeStackMap h) d1')
          (normalActionScalarCoordinate πZ (schemeStackMap h) d0') hk₁ =
        E.M ((Pseudofunctor.CoGrothendieck.map (TauCeti.Stack.twoFiberProduct.snd.{1, 0}
          (TauCeti.Stack.twoFiberProduct.snd.{1, 0}
            (schemeStackMap (AffineSpace PUnit.{1} S ↘ S)) (schemeStackMap h)) πZ)).map κ₂)
          (normalActionScalarCoordinate πZ (schemeStackMap h) d1')
          (normalActionScalarCoordinate πZ (schemeStackMap h) d0') hk₂ :=
    EM_congr (hκ₁snd.trans hκ₂snd.symm) _ _ hk₁ hk₂
  have heta1 := heta κ₁ hk₁
  have heta2 := heta κ₂ hk₂
  rw [hκ₁act] at heta1
  rw [hκ₂act] at heta2
  let eeta := ιT.mapIso (eta d1')
  have hmul_eq : normalActionScaledArrow A (ιT.map (theta x.base t x.fiber).hom) s ≫
        ιT.map (eta d1').hom =
      ιT.map ((A.m x.base s).map (theta x.base t x.fiber).hom) ≫
        ιT.map (eta d1').hom := by
    calc
      normalActionScaledArrow A (ιT.map (theta x.base t x.fiber).hom) s ≫
          ιT.map (eta d1').hom
          = ιT.map (eta d0').hom ≫
              E.M ((Pseudofunctor.CoGrothendieck.map (TauCeti.Stack.twoFiberProduct.snd.{1, 0}
                (TauCeti.Stack.twoFiberProduct.snd.{1, 0}
                  (schemeStackMap (AffineSpace PUnit.{1} S ↘ S)) (schemeStackMap h)) πZ)).map κ₁)
                (normalActionScalarCoordinate πZ (schemeStackMap h) d1')
                (normalActionScalarCoordinate πZ (schemeStackMap h) d0') hk₁ := heta1
      _ = ιT.map (eta d0').hom ≫
              E.M ((Pseudofunctor.CoGrothendieck.map (TauCeti.Stack.twoFiberProduct.snd.{1, 0}
                (TauCeti.Stack.twoFiberProduct.snd.{1, 0}
                  (schemeStackMap (AffineSpace PUnit.{1} S ↘ S)) (schemeStackMap h)) πZ)).map κ₂)
                (normalActionScalarCoordinate πZ (schemeStackMap h) d1')
                (normalActionScalarCoordinate πZ (schemeStackMap h) d0') hk₂ := by
            rw [hEM_eq]
      _ = ιT.map ((A.m x.base s).map (theta x.base t x.fiber).hom) ≫
            ιT.map (eta d1').hom := heta2.symm
  have hmul_eq' : normalActionScaledArrow A (ιT.map (theta x.base t x.fiber).hom) s ≫
        eeta.hom =
      ιT.map ((A.m x.base s).map (theta x.base t x.fiber).hom) ≫ eeta.hom := hmul_eq
  have hleft : (normalActionScaledArrow A (ιT.map (theta x.base t x.fiber).hom) s ≫
        eeta.hom) ≫ eeta.inv =
      normalActionScaledArrow A (ιT.map (theta x.base t x.fiber).hom) s := by
    rw [Category.assoc, eeta.hom_inv_id]
    exact Category.comp_id _
  have hright : ((ιT.map ((A.m x.base s).map (theta x.base t x.fiber).hom) ≫ eeta.hom) ≫
        eeta.inv) =
      ιT.map ((A.m x.base s).map (theta x.base t x.fiber).hom) := by
    rw [Category.assoc, eeta.hom_inv_id]
    exact Category.comp_id _
  calc
    normalActionScaledArrow A (ιT.map (theta x.base t x.fiber).hom) s
        = (normalActionScaledArrow A (ιT.map (theta x.base t x.fiber).hom) s ≫ eeta.hom) ≫
            eeta.inv := hleft.symm
    _ = ((ιT.map ((A.m x.base s).map (theta x.base t x.fiber).hom) ≫ eeta.hom) ≫
            eeta.inv) := by rw [hmul_eq']
    _ = ιT.map ((A.m x.base s).map (theta x.base t x.fiber).hom) := hright

set_option backward.isDefEq.respectTransparency false in
theorem scalarExtensionUnitsUnit {S B : Scheme.{0}} {Z : StackInGroupoids.{0}}
    {πZ : StackInGroupoids.Hom Z (schemeStack B)}
    {D : Type*} [Category* D] {P : Z.toSchPseudofunctor.CoGrothendieck ⥤ D}
    (E : ScalarExtensionData Z πZ P) (h : B ⟶ S)
    (A : PointedContractingA1Action (schemeStack B) Z πZ (schemeStackMap h))
    (theta : ∀ (T : Scheme.{0}) (s : Γ(T, ⊤)) (z : Z.toSchPseudofunctor.obj ⟨op T⟩),
      (A.action.app ⟨op T⟩).toFunctor.obj ((scalarSectionOnTest πZ (schemeStackMap h) T s).obj z) ≅
        E.m ⟨T, z⟩ s)
    (h1 : ∀ (T : Scheme.{0}) (z : Z.toSchPseudofunctor.obj ⟨op T⟩),
      (Pseudofunctor.CoGrothendieck.ι Z.toSchPseudofunctor T).map
        ((A.unitIso T).hom.app z ≫ (theta T 1 z).hom) = E.u ⟨T, z⟩)
    (v : ∀ (x : Z.toSchPseudofunctor.CoGrothendieck) (s : Γ(x.base, ⊤)),
        P.obj x ⟶ P.obj ⟨x.base, (A.m x.base s).obj x.fiber⟩)
    (hvdef : ∀ (x : Z.toSchPseudofunctor.CoGrothendieck) (s : Γ(x.base, ⊤)),
      v x s = E.unit x s ≫ P.map ((Pseudofunctor.CoGrothendieck.ι Z.toSchPseudofunctor x.base).map
        (theta x.base s x.fiber).inv))
    (x : Z.toSchPseudofunctor.CoGrothendieck) :
    v x 1 = P.map ((Pseudofunctor.CoGrothendieck.ι Z.toSchPseudofunctor x.base).map
      ((A.unitIso x.base).hom.app x.fiber)) := by
  let ιT := Pseudofunctor.CoGrothendieck.ι Z.toSchPseudofunctor x.base
  let a := (A.unitIso x.base).hom.app x.fiber
  let b := theta x.base 1 x.fiber
  have hstep : P.map (ιT.map a) ≫ P.map (ιT.map b.hom) = E.unit x 1 := by
    calc
      P.map (ιT.map a) ≫ P.map (ιT.map b.hom)
          = P.map (ιT.map a ≫ ιT.map b.hom) := (P.map_comp _ _).symm
      _ = P.map (ιT.map (a ≫ b.hom)) := by
            exact congrArg P.map (CategoryTheory.Functor.map_comp ιT a b.hom).symm
      _ = P.map (E.u ⟨x.base, x.fiber⟩) := by rw [h1 x.base x.fiber]
      _ = E.unit x 1 := E.one x
  have hcomp : P.map (ιT.map b.hom) ≫ P.map (ιT.map b.inv) = 𝟙 (P.obj _) := by
    have hι : ιT.map b.hom ≫ ιT.map b.inv = 𝟙 _ := by
      calc
        ιT.map b.hom ≫ ιT.map b.inv
            = ιT.map (b.hom ≫ b.inv) :=
                (CategoryTheory.Functor.map_comp ιT b.hom b.inv).symm
        _ = ιT.map (𝟙 _) := by rw [b.hom_inv_id]
        _ = 𝟙 _ := CategoryTheory.Functor.map_id ιT _
    calc
      P.map (ιT.map b.hom) ≫ P.map (ιT.map b.inv)
          = P.map (ιT.map b.hom ≫ ιT.map b.inv) := (P.map_comp _ _).symm
      _ = P.map (𝟙 _) := by rw [hι]
      _ = 𝟙 _ := P.map_id _
  calc
    v x 1 = E.unit x 1 ≫ P.map (ιT.map b.inv) := hvdef x 1
    _ = (P.map (ιT.map a) ≫ P.map (ιT.map b.hom)) ≫ P.map (ιT.map b.inv) := by
          rw [hstep]
    _ = P.map (ιT.map a) ≫ (P.map (ιT.map b.hom) ≫ P.map (ιT.map b.inv)) := by
          rw [Category.assoc]
    _ = P.map (ιT.map a) ≫ 𝟙 _ := by rw [hcomp]; rfl
    _ = P.map (ιT.map a) := by exact Category.comp_id _

set_option backward.isDefEq.respectTransparency false in
theorem scalarExtensionUnitsMul {S B : Scheme.{0}} {Z : StackInGroupoids.{0}}
    {πZ : StackInGroupoids.Hom Z (schemeStack B)}
    {D : Type*} [Category* D] {P : Z.toSchPseudofunctor.CoGrothendieck ⥤ D}
    (E : ScalarExtensionData Z πZ P) (h : B ⟶ S)
    (A : PointedContractingA1Action (schemeStack B) Z πZ (schemeStackMap h))
    (eta : ∀ d : (actionDomain (schemeStack B) Z πZ (schemeStackMap h)).CoGrothendieck,
      (A.action.app ⟨op d.base⟩).toFunctor.obj d.fiber ≅
        E.m ((Pseudofunctor.CoGrothendieck.map (TauCeti.Stack.twoFiberProduct.snd.{1, 0}
          (TauCeti.Stack.twoFiberProduct.snd.{1, 0}
            (schemeStackMap (AffineSpace PUnit.{1} S ↘ S)) (schemeStackMap h)) πZ)).obj d)
          (normalActionScalarCoordinate πZ (schemeStackMap h) d))
    (heta : ∀ {d' d : (actionDomain (schemeStack B) Z πZ (schemeStackMap h)).CoGrothendieck}
      (k : d' ⟶ d)
      (hk : ((Pseudofunctor.CoGrothendieck.map (TauCeti.Stack.twoFiberProduct.snd.{1, 0}
          (TauCeti.Stack.twoFiberProduct.snd.{1, 0}
            (schemeStackMap (AffineSpace PUnit.{1} S ↘ S)) (schemeStackMap h)) πZ)).map k).base.appTop
          (normalActionScalarCoordinate πZ (schemeStackMap h) d) =
        normalActionScalarCoordinate πZ (schemeStackMap h) d'),
      (Pseudofunctor.CoGrothendieck.map A.action).map k ≫
          (Pseudofunctor.CoGrothendieck.ι Z.toSchPseudofunctor d.base).map (eta d).hom =
        (Pseudofunctor.CoGrothendieck.ι Z.toSchPseudofunctor d'.base).map (eta d').hom ≫
          E.M ((Pseudofunctor.CoGrothendieck.map (TauCeti.Stack.twoFiberProduct.snd.{1, 0}
            (TauCeti.Stack.twoFiberProduct.snd.{1, 0}
              (schemeStackMap (AffineSpace PUnit.{1} S ↘ S)) (schemeStackMap h)) πZ)).map k)
            (normalActionScalarCoordinate πZ (schemeStackMap h) d)
            (normalActionScalarCoordinate πZ (schemeStackMap h) d') hk)
    (theta : ∀ (T : Scheme.{0}) (s : Γ(T, ⊤)) (z : Z.toSchPseudofunctor.obj ⟨op T⟩),
      (A.action.app ⟨op T⟩).toFunctor.obj ((scalarSectionOnTest πZ (schemeStackMap h) T s).obj z) ≅
        E.m ⟨T, z⟩ s)
    (hmu : ∀ (T : Scheme.{0}) (s t : Γ(T, ⊤)) (z : Z.toSchPseudofunctor.obj ⟨op T⟩),
      (Pseudofunctor.CoGrothendieck.ι Z.toSchPseudofunctor T).map
        ((A.assocIso T s t).hom.app z ≫
          (A.m T s).map (theta T t z).hom ≫ (theta T s (E.m ⟨T, z⟩ t)).hom) =
        (Pseudofunctor.CoGrothendieck.ι Z.toSchPseudofunctor T).map (theta T (s * t) z).hom ≫
          E.μ ⟨T, z⟩ s t)
    (v : ∀ (x : Z.toSchPseudofunctor.CoGrothendieck) (s : Γ(x.base, ⊤)),
        P.obj x ⟶ P.obj ⟨x.base, (A.m x.base s).obj x.fiber⟩)
    (hvdef : ∀ (x : Z.toSchPseudofunctor.CoGrothendieck) (s : Γ(x.base, ⊤)),
      v x s = E.unit x s ≫ P.map ((Pseudofunctor.CoGrothendieck.ι Z.toSchPseudofunctor x.base).map
        (theta x.base s x.fiber).inv))
    (hnat : ∀ {x y : Z.toSchPseudofunctor.CoGrothendieck} (k : x ⟶ y) (s : Γ(y.base, ⊤)),
        P.map k ≫ v y s = v x (k.base.appTop s) ≫ P.map (normalActionScaledArrow A k s))
    (x : Z.toSchPseudofunctor.CoGrothendieck) (s t : Γ(x.base, ⊤)) :
    v x (s * t) ≫ P.map ((Pseudofunctor.CoGrothendieck.ι Z.toSchPseudofunctor x.base).map
      ((A.assocIso x.base s t).hom.app x.fiber)) =
        v x t ≫ v ⟨x.base, (A.m x.base t).obj x.fiber⟩ s := by
  let ιT := Pseudofunctor.CoGrothendieck.ι Z.toSchPseudofunctor x.base
  have hscaled : normalActionScaledArrow A (ιT.map (theta x.base t x.fiber).hom) s =
      ιT.map ((A.m x.base s).map (theta x.base t x.fiber).hom) :=
    scalarExtensionUnitsScaled E h A eta heta theta x s t
  have hmuW : ιT.map ((A.assocIso x.base s t).hom.app x.fiber) ≫
        ιT.map (((A.m x.base s).map (theta x.base t x.fiber).hom) ≫
          (theta x.base s (E.m x t)).hom) =
      ιT.map (theta x.base (s * t) x.fiber).hom ≫ E.μ x s t := by
    have h := hmu x.base s t x.fiber
    rw [CategoryTheory.Functor.map_comp] at h
    exact h
  have hWmap : P.map (ιT.map (((A.m x.base s).map (theta x.base t x.fiber).hom) ≫
        (theta x.base s (E.m x t)).hom)) =
      P.map (ιT.map ((A.m x.base s).map (theta x.base t x.fiber).hom)) ≫
      P.map (ιT.map (theta x.base s (E.m x t)).hom) := by
    rw [CategoryTheory.Functor.map_comp, P.map_comp]
  have hkv := hnat (x := ⟨x.base, (A.m x.base t).obj x.fiber⟩)
    (y := ⟨x.base, E.m x t⟩) (ιT.map (theta x.base t x.fiber).hom) s
  rw [hscaled] at hkv
  have hkv' : E.unit ⟨x.base, (A.m x.base t).obj x.fiber⟩ s ≫
        P.map (ιT.map (theta x.base s ((A.m x.base t).obj x.fiber)).inv) ≫
        P.map (ιT.map ((A.m x.base s).map (theta x.base t x.fiber).hom)) =
      P.map (ιT.map (theta x.base t x.fiber).hom) ≫
        E.unit ⟨x.base, E.m x t⟩ s ≫
        P.map (ιT.map (theta x.base s (E.m x t)).inv) := by
    have h2 := hkv.symm
    rw [hvdef ⟨x.base, E.m x t⟩ s] at h2
    change v ⟨x.base, (A.m x.base t).obj x.fiber⟩ s ≫
        P.map (ιT.map ((A.m x.base s).map (theta x.base t x.fiber).hom)) =
      P.map (ιT.map (theta x.base t x.fiber).hom) ≫
        E.unit ⟨x.base, E.m x t⟩ s ≫
        P.map (ιT.map (theta x.base s (E.m x t)).inv) at h2
    rw [hvdef ⟨x.base, (A.m x.base t).obj x.fiber⟩ s] at h2
    have h2' : (E.unit ⟨x.base, (A.m x.base t).obj x.fiber⟩ s ≫
          P.map (ιT.map (theta x.base s ((A.m x.base t).obj x.fiber)).inv)) ≫
          P.map (ιT.map ((A.m x.base s).map (theta x.base t x.fiber).hom)) =
        P.map (ιT.map (theta x.base t x.fiber).hom) ≫
          E.unit ⟨x.base, E.m x t⟩ s ≫
          P.map (ιT.map (theta x.base s (E.m x t)).inv) := by
      change (E.unit ⟨x.base, (A.m x.base t).obj x.fiber⟩ s ≫
          P.map (ιT.map (theta x.base s ((A.m x.base t).obj x.fiber)).inv)) ≫
          P.map (ιT.map ((A.m x.base s).map (theta x.base t x.fiber).hom)) =
        P.map (ιT.map (theta x.base t x.fiber).hom) ≫
          E.unit ⟨x.base, E.m x t⟩ s ≫
          P.map (ιT.map (theta x.base s (E.m x t)).inv) at h2
      exact h2
    calc
      E.unit ⟨x.base, (A.m x.base t).obj x.fiber⟩ s ≫
          P.map (ιT.map (theta x.base s ((A.m x.base t).obj x.fiber)).inv) ≫
          P.map (ιT.map ((A.m x.base s).map (theta x.base t x.fiber).hom))
          = (E.unit ⟨x.base, (A.m x.base t).obj x.fiber⟩ s ≫
              P.map (ιT.map (theta x.base s ((A.m x.base t).obj x.fiber)).inv)) ≫
              P.map (ιT.map ((A.m x.base s).map (theta x.base t x.fiber).hom)) :=
              (Category.assoc (E.unit ⟨x.base, (A.m x.base t).obj x.fiber⟩ s)
                (P.map (ιT.map (theta x.base s ((A.m x.base t).obj x.fiber)).inv))
                (P.map (ιT.map ((A.m x.base s).map (theta x.base t x.fiber).hom)))).symm
      _ = P.map (ιT.map (theta x.base t x.fiber).hom) ≫
            E.unit ⟨x.base, E.m x t⟩ s ≫
            P.map (ιT.map (theta x.base s (E.m x t)).inv) := h2'
  have hPk : P.map (ιT.map (theta x.base t x.fiber).inv) ≫
      P.map (ιT.map (theta x.base t x.fiber).hom) = 𝟙 (P.obj _) := by
    rw [← P.map_comp, ← CategoryTheory.Functor.map_comp,
      (theta x.base t x.fiber).inv_hom_id]
    simp only [CategoryTheory.Functor.map_id]
  have hPe : P.map (ιT.map (theta x.base s (E.m x t)).inv) ≫
      P.map (ιT.map (theta x.base s (E.m x t)).hom) = 𝟙 (P.obj _) := by
    rw [← P.map_comp, ← CategoryTheory.Functor.map_comp,
      (theta x.base s (E.m x t)).inv_hom_id]
    simp only [CategoryTheory.Functor.map_id]
  have hTst : P.map (ιT.map (theta x.base (s * t) x.fiber).inv) ≫
      P.map (ιT.map (theta x.base (s * t) x.fiber).hom) = 𝟙 (P.obj _) := by
    rw [← P.map_comp, ← CategoryTheory.Functor.map_comp,
      (theta x.base (s * t) x.fiber).inv_hom_id]
    simp only [CategoryTheory.Functor.map_id]
  have hinner : P.map (ιT.map (theta x.base t x.fiber).inv) ≫
        E.unit ⟨x.base, (A.m x.base t).obj x.fiber⟩ s ≫
        P.map (ιT.map (theta x.base s ((A.m x.base t).obj x.fiber)).inv) ≫
        P.map (ιT.map (((A.m x.base s).map (theta x.base t x.fiber).hom) ≫
          (theta x.base s (E.m x t)).hom)) =
      E.unit ⟨x.base, E.m x t⟩ s := by
    calc
      P.map (ιT.map (theta x.base t x.fiber).inv) ≫
          E.unit ⟨x.base, (A.m x.base t).obj x.fiber⟩ s ≫
          P.map (ιT.map (theta x.base s ((A.m x.base t).obj x.fiber)).inv) ≫
          P.map (ιT.map (((A.m x.base s).map (theta x.base t x.fiber).hom) ≫
            (theta x.base s (E.m x t)).hom))
          = P.map (ιT.map (theta x.base t x.fiber).inv) ≫
              (E.unit ⟨x.base, (A.m x.base t).obj x.fiber⟩ s ≫
                P.map (ιT.map (theta x.base s ((A.m x.base t).obj x.fiber)).inv) ≫
                P.map (ιT.map ((A.m x.base s).map (theta x.base t x.fiber).hom)) ≫
                P.map (ιT.map (theta x.base s (E.m x t)).hom)) := by
                rw [hWmap]
          _ = P.map (ιT.map (theta x.base t x.fiber).inv) ≫
              ((E.unit ⟨x.base, (A.m x.base t).obj x.fiber⟩ s ≫
                P.map (ιT.map (theta x.base s ((A.m x.base t).obj x.fiber)).inv) ≫
                P.map (ιT.map ((A.m x.base s).map (theta x.base t x.fiber).hom))) ≫
                P.map (ιT.map (theta x.base s (E.m x t)).hom)) := by
                exact congrArg (fun q =>
                  P.map (ιT.map (theta x.base t x.fiber).inv) ≫ q) (by
                  calc
                    E.unit ⟨x.base, (A.m x.base t).obj x.fiber⟩ s ≫
                        P.map (ιT.map (theta x.base s ((A.m x.base t).obj x.fiber)).inv) ≫
                        P.map (ιT.map ((A.m x.base s).map (theta x.base t x.fiber).hom)) ≫
                        P.map (ιT.map (theta x.base s (E.m x t)).hom)
                        = E.unit ⟨x.base, (A.m x.base t).obj x.fiber⟩ s ≫
                            ((P.map (ιT.map (theta x.base s ((A.m x.base t).obj x.fiber)).inv) ≫
                              P.map (ιT.map ((A.m x.base s).map (theta x.base t x.fiber).hom))) ≫
                              P.map (ιT.map (theta x.base s (E.m x t)).hom)) := by
                                exact congrArg (fun q =>
                                  E.unit ⟨x.base, (A.m x.base t).obj x.fiber⟩ s ≫ q)
                                  (Category.assoc
                                    (P.map (ιT.map (theta x.base s ((A.m x.base t).obj x.fiber)).inv))
                                    (P.map (ιT.map ((A.m x.base s).map (theta x.base t x.fiber).hom)))
                                    (P.map (ιT.map (theta x.base s (E.m x t)).hom))).symm
                    _ = (E.unit ⟨x.base, (A.m x.base t).obj x.fiber⟩ s ≫
                          (P.map (ιT.map (theta x.base s ((A.m x.base t).obj x.fiber)).inv) ≫
                            P.map (ιT.map ((A.m x.base s).map (theta x.base t x.fiber).hom)))) ≫
                          P.map (ιT.map (theta x.base s (E.m x t)).hom) :=
                          (Category.assoc (E.unit ⟨x.base, (A.m x.base t).obj x.fiber⟩ s)
                            (P.map (ιT.map (theta x.base s ((A.m x.base t).obj x.fiber)).inv) ≫
                              P.map (ιT.map ((A.m x.base s).map (theta x.base t x.fiber).hom)))
                            (P.map (ιT.map (theta x.base s (E.m x t)).hom))).symm)
          _ = P.map (ιT.map (theta x.base t x.fiber).inv) ≫
              ((P.map (ιT.map (theta x.base t x.fiber).hom) ≫
                E.unit ⟨x.base, E.m x t⟩ s ≫
                P.map (ιT.map (theta x.base s (E.m x t)).inv)) ≫
                P.map (ιT.map (theta x.base s (E.m x t)).hom)) := by
                exact congrArg (fun q => P.map (ιT.map (theta x.base t x.fiber).inv) ≫
                  (q ≫ P.map (ιT.map (theta x.base s (E.m x t)).hom))) hkv'
          _ = P.map (ιT.map (theta x.base t x.fiber).inv) ≫
              (P.map (ιT.map (theta x.base t x.fiber).hom) ≫
                ((E.unit ⟨x.base, E.m x t⟩ s ≫
                  P.map (ιT.map (theta x.base s (E.m x t)).inv)) ≫
                  P.map (ιT.map (theta x.base s (E.m x t)).hom))) := by
                exact congrArg (fun q => P.map (ιT.map (theta x.base t x.fiber).inv) ≫ q)
                  (Category.assoc (P.map (ιT.map (theta x.base t x.fiber).hom))
                    (E.unit ⟨x.base, E.m x t⟩ s ≫
                      P.map (ιT.map (theta x.base s (E.m x t)).inv))
                    (P.map (ιT.map (theta x.base s (E.m x t)).hom)))
          _ = P.map (ιT.map (theta x.base t x.fiber).inv) ≫
              (P.map (ιT.map (theta x.base t x.fiber).hom) ≫
                (E.unit ⟨x.base, E.m x t⟩ s ≫
                  (P.map (ιT.map (theta x.base s (E.m x t)).inv) ≫
                    P.map (ιT.map (theta x.base s (E.m x t)).hom)))) := by
                exact congrArg (fun q =>
                  P.map (ιT.map (theta x.base t x.fiber).inv) ≫
                    (P.map (ιT.map (theta x.base t x.fiber).hom) ≫ q))
                  (Category.assoc (E.unit ⟨x.base, E.m x t⟩ s)
                    (P.map (ιT.map (theta x.base s (E.m x t)).inv))
                    (P.map (ιT.map (theta x.base s (E.m x t)).hom)))
          _ = P.map (ιT.map (theta x.base t x.fiber).inv) ≫
              (P.map (ιT.map (theta x.base t x.fiber).hom) ≫
                (E.unit ⟨x.base, E.m x t⟩ s ≫ 𝟙 _)) := by
                exact congrArg (fun q =>
                  P.map (ιT.map (theta x.base t x.fiber).inv) ≫
                    (P.map (ιT.map (theta x.base t x.fiber).hom) ≫
                      (E.unit ⟨x.base, E.m x t⟩ s ≫ q))) hPe
          _ = P.map (ιT.map (theta x.base t x.fiber).inv) ≫
              (P.map (ιT.map (theta x.base t x.fiber).hom) ≫
                E.unit ⟨x.base, E.m x t⟩ s) := by
                exact congrArg (fun q =>
                  P.map (ιT.map (theta x.base t x.fiber).inv) ≫
                    (P.map (ιT.map (theta x.base t x.fiber).hom) ≫ q))
                  (Category.comp_id (E.unit ⟨x.base, E.m x t⟩ s))
          _ = (P.map (ιT.map (theta x.base t x.fiber).inv) ≫
                P.map (ιT.map (theta x.base t x.fiber).hom)) ≫
                E.unit ⟨x.base, E.m x t⟩ s :=
                (Category.assoc _ _ _).symm
          _ = E.unit ⟨x.base, E.m x t⟩ s := by
                have hh := congrArg (fun q => q ≫ E.unit ⟨x.base, E.m x t⟩ s) hPk
                rw [hh]
                exact Category.id_comp _
  have hL : (v x (s * t) ≫ P.map (ιT.map ((A.assocIso x.base s t).hom.app x.fiber))) ≫
        P.map (ιT.map (((A.m x.base s).map (theta x.base t x.fiber).hom) ≫
          (theta x.base s (E.m x t)).hom)) =
      E.unit x t ≫ E.unit ⟨x.base, E.m x t⟩ s := by
    rw [hvdef x (s * t)]
    change ((E.unit x (s * t) ≫ P.map (ιT.map (theta x.base (s * t) x.fiber).inv)) ≫
        P.map (ιT.map ((A.assocIso x.base s t).hom.app x.fiber))) ≫
        P.map (ιT.map (((A.m x.base s).map (theta x.base t x.fiber).hom) ≫
          (theta x.base s (E.m x t)).hom)) =
      E.unit x t ≫ E.unit ⟨x.base, E.m x t⟩ s
    calc
      ((E.unit x (s * t) ≫ P.map (ιT.map (theta x.base (s * t) x.fiber).inv)) ≫
          P.map (ιT.map ((A.assocIso x.base s t).hom.app x.fiber))) ≫
          P.map (ιT.map (((A.m x.base s).map (theta x.base t x.fiber).hom) ≫
            (theta x.base s (E.m x t)).hom))
          = (E.unit x (s * t) ≫ P.map (ιT.map (theta x.base (s * t) x.fiber).inv)) ≫
              (P.map (ιT.map ((A.assocIso x.base s t).hom.app x.fiber)) ≫
                P.map (ιT.map (((A.m x.base s).map (theta x.base t x.fiber).hom) ≫
                  (theta x.base s (E.m x t)).hom))) :=
              Category.assoc _ _ _
      _ = E.unit x (s * t) ≫ (P.map (ιT.map (theta x.base (s * t) x.fiber).inv) ≫
              (P.map (ιT.map ((A.assocIso x.base s t).hom.app x.fiber)) ≫
                P.map (ιT.map (((A.m x.base s).map (theta x.base t x.fiber).hom) ≫
                  (theta x.base s (E.m x t)).hom)))) :=
              Category.assoc _ _ _
      _ = E.unit x (s * t) ≫ (P.map (ιT.map (theta x.base (s * t) x.fiber).inv) ≫
              P.map (ιT.map ((A.assocIso x.base s t).hom.app x.fiber) ≫
                ιT.map (((A.m x.base s).map (theta x.base t x.fiber).hom) ≫
                  (theta x.base s (E.m x t)).hom))) := by
              rw [← P.map_comp]
      _ = E.unit x (s * t) ≫ (P.map (ιT.map (theta x.base (s * t) x.fiber).inv) ≫
              P.map (ιT.map (theta x.base (s * t) x.fiber).hom ≫ E.μ x s t)) := by
              rw [hmuW]
      _ = E.unit x (s * t) ≫ (P.map (ιT.map (theta x.base (s * t) x.fiber).inv) ≫
              (P.map (ιT.map (theta x.base (s * t) x.fiber).hom) ≫
                P.map (E.μ x s t))) := by
              rw [P.map_comp]
      _ = E.unit x (s * t) ≫
              ((P.map (ιT.map (theta x.base (s * t) x.fiber).inv) ≫
                P.map (ιT.map (theta x.base (s * t) x.fiber).hom)) ≫
                P.map (E.μ x s t)) := by
              exact congrArg (fun q => E.unit x (s * t) ≫ q)
                (Category.assoc _ _ _).symm
      _ = E.unit x (s * t) ≫ (𝟙 _ ≫ P.map (E.μ x s t)) := by
              exact congrArg (fun q =>
                E.unit x (s * t) ≫ (q ≫ P.map (E.μ x s t))) hTst
      _ = E.unit x (s * t) ≫ P.map (E.μ x s t) := by
              exact congrArg (fun q => E.unit x (s * t) ≫ q) (Category.id_comp _)
      _ = E.unit x t ≫ E.unit ⟨x.base, E.m x t⟩ s := E.mul x s t
  have hR : (v x t ≫ v ⟨x.base, (A.m x.base t).obj x.fiber⟩ s) ≫
        P.map (ιT.map (((A.m x.base s).map (theta x.base t x.fiber).hom) ≫
          (theta x.base s (E.m x t)).hom)) =
      E.unit x t ≫ E.unit ⟨x.base, E.m x t⟩ s := by
    rw [hvdef x t, hvdef ⟨x.base, (A.m x.base t).obj x.fiber⟩ s]
    change ((E.unit x t ≫ P.map (ιT.map (theta x.base t x.fiber).inv)) ≫
        (E.unit ⟨x.base, (A.m x.base t).obj x.fiber⟩ s ≫
          P.map (ιT.map (theta x.base s ((A.m x.base t).obj x.fiber)).inv))) ≫
        P.map (ιT.map (((A.m x.base s).map (theta x.base t x.fiber).hom) ≫
          (theta x.base s (E.m x t)).hom)) =
      E.unit x t ≫ E.unit ⟨x.base, E.m x t⟩ s
    calc
      ((E.unit x t ≫ P.map (ιT.map (theta x.base t x.fiber).inv)) ≫
          (E.unit ⟨x.base, (A.m x.base t).obj x.fiber⟩ s ≫
            P.map (ιT.map (theta x.base s ((A.m x.base t).obj x.fiber)).inv))) ≫
          P.map (ιT.map (((A.m x.base s).map (theta x.base t x.fiber).hom) ≫
            (theta x.base s (E.m x t)).hom))
          = (E.unit x t ≫ P.map (ιT.map (theta x.base t x.fiber).inv)) ≫
              ((E.unit ⟨x.base, (A.m x.base t).obj x.fiber⟩ s ≫
                P.map (ιT.map (theta x.base s ((A.m x.base t).obj x.fiber)).inv)) ≫
                P.map (ιT.map (((A.m x.base s).map (theta x.base t x.fiber).hom) ≫
                  (theta x.base s (E.m x t)).hom))) :=
              Category.assoc _ _ _
      _ = (E.unit x t ≫ P.map (ιT.map (theta x.base t x.fiber).inv)) ≫
              (E.unit ⟨x.base, (A.m x.base t).obj x.fiber⟩ s ≫
                (P.map (ιT.map (theta x.base s ((A.m x.base t).obj x.fiber)).inv) ≫
                  P.map (ιT.map (((A.m x.base s).map (theta x.base t x.fiber).hom) ≫
                    (theta x.base s (E.m x t)).hom)))) := by
              exact congrArg (fun q =>
                (E.unit x t ≫ P.map (ιT.map (theta x.base t x.fiber).inv)) ≫ q)
                (Category.assoc _ _ _)
      _ = E.unit x t ≫ (P.map (ιT.map (theta x.base t x.fiber).inv) ≫
              (E.unit ⟨x.base, (A.m x.base t).obj x.fiber⟩ s ≫
                (P.map (ιT.map (theta x.base s ((A.m x.base t).obj x.fiber)).inv) ≫
                  P.map (ιT.map (((A.m x.base s).map (theta x.base t x.fiber).hom) ≫
                    (theta x.base s (E.m x t)).hom))))) :=
              Category.assoc _ _ _
      _ = E.unit x t ≫ E.unit ⟨x.base, E.m x t⟩ s := by
              exact congrArg (fun q => E.unit x t ≫ q) hinner
  have hboth :
      (v x (s * t) ≫ P.map (ιT.map ((A.assocIso x.base s t).hom.app x.fiber))) ≫
          P.map (ιT.map (((A.m x.base s).map (theta x.base t x.fiber).hom) ≫
            (theta x.base s (E.m x t)).hom)) =
        (v x t ≫ v ⟨x.base, (A.m x.base t).obj x.fiber⟩ s) ≫
          P.map (ιT.map (((A.m x.base s).map (theta x.base t x.fiber).hom) ≫
            (theta x.base s (E.m x t)).hom)) := hL.trans hR.symm
  let PW := P.mapIso (ιT.mapIso ((A.m x.base s).mapIso (theta x.base t x.fiber) ≪≫
    (theta x.base s (E.m x t))))
  have hPW : PW.hom = P.map (ιT.map (((A.m x.base s).map (theta x.base t x.fiber).hom) ≫
      (theta x.base s (E.m x t)).hom)) := rfl
  rw [← hPW] at hboth
  have hboth' :
      (v x (s * t) ≫ P.map (ιT.map ((A.assocIso x.base s t).hom.app x.fiber))) ≫ PW.hom =
        (v x t ≫ v ⟨x.base, (A.m x.base t).obj x.fiber⟩ s) ≫ PW.hom := hboth
  calc
    v x (s * t) ≫ P.map (ιT.map ((A.assocIso x.base s t).hom.app x.fiber))
        = (v x (s * t) ≫ P.map (ιT.map ((A.assocIso x.base s t).hom.app x.fiber))) ≫ 𝟙 _ :=
            (Category.comp_id _).symm
    _ = (v x (s * t) ≫ P.map (ιT.map ((A.assocIso x.base s t).hom.app x.fiber))) ≫
          (PW.hom ≫ PW.inv) := by
            exact (congrArg (fun q =>
              (v x (s * t) ≫ P.map (ιT.map ((A.assocIso x.base s t).hom.app x.fiber))) ≫ q)
              PW.hom_inv_id).symm
    _ = ((v x (s * t) ≫ P.map (ιT.map ((A.assocIso x.base s t).hom.app x.fiber))) ≫
          PW.hom) ≫ PW.inv :=
            (Category.assoc _ _ _).symm
    _ = ((v x t ≫ v ⟨x.base, (A.m x.base t).obj x.fiber⟩ s) ≫ PW.hom) ≫ PW.inv := by
            exact congrArg (fun q => q ≫ PW.inv) hboth'
    _ = (v x t ≫ v ⟨x.base, (A.m x.base t).obj x.fiber⟩ s) ≫ (PW.hom ≫ PW.inv) :=
            Category.assoc _ _ _
    _ = v x t ≫ v ⟨x.base, (A.m x.base t).obj x.fiber⟩ s := by
            have hh := congrArg (fun q =>
              (v x t ≫ v ⟨x.base, (A.m x.base t).obj x.fiber⟩ s) ≫ q) PW.hom_inv_id
            rw [hh]
            exact Category.comp_id _

set_option backward.isDefEq.respectTransparency false in
theorem scalarExtensionUnits {S B : Scheme.{0}} {Z : StackInGroupoids.{0}}
    {πZ : StackInGroupoids.Hom Z (schemeStack B)}
    {D : Type*} [Category* D] {P : Z.toSchPseudofunctor.CoGrothendieck ⥤ D}
    (E : ScalarExtensionData Z πZ P) (h : B ⟶ S) :
    ∃ (A : PointedContractingA1Action (schemeStack B) Z πZ (schemeStackMap h))
      (v : ∀ (x : Z.toSchPseudofunctor.CoGrothendieck) (s : Γ(x.base, ⊤)),
        P.obj x ⟶ P.obj ⟨x.base, (A.m x.base s).obj x.fiber⟩),
      (∀ x s, ∃ f : E.m x s ⟶ (A.m x.base s).obj x.fiber,
        v x s = E.unit x s ≫ P.map ((Pseudofunctor.CoGrothendieck.ι Z.toSchPseudofunctor x.base).map f)) ∧
      (∀ {x y : Z.toSchPseudofunctor.CoGrothendieck} (k : x ⟶ y) (s : Γ(y.base, ⊤)),
        P.map k ≫ v y s = v x (k.base.appTop s) ≫ P.map (normalActionScaledArrow A k s)) ∧
      quotientScalarCarrierLaws (P := P) h A v := by
  refine Exists.elim (scalarExtensionCoherence E h) fun A hA => ?_
  refine Exists.elim hA fun hz hA' => ?_
  refine Exists.elim hA' fun eta hA'' => ?_
  refine Exists.elim hA''.2 fun theta hTheta => ?_
  have htheta := hTheta.1
  have h1 := hTheta.2.1
  have hmu := hTheta.2.2.2
  let v : ∀ (x : Z.toSchPseudofunctor.CoGrothendieck) (s : Γ(x.base, ⊤)),
      P.obj x ⟶ P.obj ⟨x.base, (A.m x.base s).obj x.fiber⟩ :=
    fun x s => E.unit x s ≫ P.map ((Pseudofunctor.CoGrothendieck.ι Z.toSchPseudofunctor x.base).map
      (theta x.base s x.fiber).inv)
  have hvdef : ∀ (x : Z.toSchPseudofunctor.CoGrothendieck) (s : Γ(x.base, ⊤)),
      v x s = E.unit x s ≫ P.map ((Pseudofunctor.CoGrothendieck.ι Z.toSchPseudofunctor x.base).map
        (theta x.base s x.fiber).inv) := fun _ _ => rfl
  obtain ⟨hv, hnat⟩ := scalarExtensionUnitsNat E h A eta hA''.1 theta htheta v hvdef
  refine ⟨A, v, hv, hnat, ?_⟩
  change (∀ (x : Z.toSchPseudofunctor.CoGrothendieck),
      v x 1 = P.map ((Pseudofunctor.CoGrothendieck.ι Z.toSchPseudofunctor x.base).map
        ((A.unitIso x.base).hom.app x.fiber))) ∧
    (∀ (x : Z.toSchPseudofunctor.CoGrothendieck) (s t : Γ(x.base, ⊤)),
      v x (s * t) ≫ P.map ((Pseudofunctor.CoGrothendieck.ι Z.toSchPseudofunctor x.base).map
        ((A.assocIso x.base s t).hom.app x.fiber)) =
      v x t ≫ v ⟨x.base, (A.m x.base t).obj x.fiber⟩ s)
  refine ⟨?_, ?_⟩
  · intro x
    exact scalarExtensionUnitsUnit E h A theta h1 v hvdef x
  · intro x s t
    exact scalarExtensionUnitsMul E h A eta hA''.1 theta hmu v hvdef hnat x s t

end HodgeAtoms.Stack.CotangentLocal
