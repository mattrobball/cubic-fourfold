module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action_pullback_maps
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action_m

@[expose] public noncomputable section

open CategoryTheory Limits Bicategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack CategoricalPullback
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Cones

universe u

set_option quotPrecheck false
local notation "atTest(" f ", " T ")" => ((f).app ⟨op T⟩).toFunctor
local notation "fibre(" X ", " T ")" => (X).toSchPseudofunctor.obj ⟨op T⟩
set_option hygiene false in
local notation "over(" T ", " s ", " w ")" =>
  scalarOverAt (S := S) (X := Y) (Z := W) qY pY maps.2.1 maps.2.2 T s w


set_option backward.isDefEq.respectTransparency false in
/-- First-projection naturality from the two projection compatibilities, over abstract
functors. -/
private theorem pullbackAssocNaturalityFirst
    {C₁ C₂ : Type*} [CategoryTheory.Category C₁] [CategoryTheory.Category C₂]
    {mst mt ms : C₁ ⥤ C₁} {Fst : C₁ ⥤ C₂} {Amt Ams Amst : C₂ ⥤ C₂}
    (Pst : mst ⋙ Fst ≅ Fst ⋙ Amst) (Ps : ms ⋙ Fst ≅ Fst ⋙ Ams)
    (Pt : mt ⋙ Fst ≅ Fst ⋙ Amt) (Aas : Amst ≅ Amt ⋙ Ams)
    {w₁ w₂ : C₁} (f : w₁ ⟶ w₂)
    (c₁ : (mst).obj w₁ ⟶ ((mt ⋙ ms).obj w₁))
    (c₂ : (mst).obj w₂ ⟶ ((mt ⋙ ms).obj w₂))
    (hTwo₁ : Fst.map c₁ ≫ Ps.hom.app ((mt).obj w₁) ≫ Ams.map (Pt.hom.app w₁) =
      Pst.hom.app w₁ ≫ Aas.hom.app (Fst.obj w₁))
    (hTwo₂ : Fst.map c₂ ≫ Ps.hom.app ((mt).obj w₂) ≫ Ams.map (Pt.hom.app w₂) =
      Pst.hom.app w₂ ≫ Aas.hom.app (Fst.obj w₂)) :
    Fst.map ((mst).map f ≫ c₂) = Fst.map (c₁ ≫ ((mt ⋙ ms).map f)) := by
  have hM_t : Fst.map ((mt).map f) ≫ Pt.hom.app w₂ =
      Pt.hom.app w₁ ≫ Amt.map (Fst.map f) :=
    Pt.hom.naturality f
  have hM_s : Fst.map ((ms).map ((mt).map f)) ≫ Ps.hom.app ((mt).obj w₂) =
      Ps.hom.app ((mt).obj w₁) ≫ Ams.map (Fst.map ((mt).map f)) :=
    Ps.hom.naturality ((mt).map f)
  have hM_st : Fst.map ((mst).map f) ≫ Pst.hom.app w₂ =
      Pst.hom.app w₁ ≫ Amst.map (Fst.map f) :=
    Pst.hom.naturality f
  have hA : Amst.map (Fst.map f) ≫ Aas.hom.app (Fst.obj w₂) =
      Aas.hom.app (Fst.obj w₁) ≫ Ams.map (Amt.map (Fst.map f)) :=
    Aas.hom.naturality (Fst.map f)
  have hSuffix : Ps.hom.app ((mt).obj w₁) ≫ Ams.map (Pt.hom.app w₁) ≫
        Ams.map (Amt.map (Fst.map f)) =
      Fst.map ((ms).map ((mt).map f)) ≫
        (Ps.hom.app ((mt).obj w₂) ≫ Ams.map (Pt.hom.app w₂)) := by
    calc Ps.hom.app ((mt).obj w₁) ≫ Ams.map (Pt.hom.app w₁) ≫
          Ams.map (Amt.map (Fst.map f))
        = Ps.hom.app ((mt).obj w₁) ≫
            Ams.map (Pt.hom.app w₁ ≫ Amt.map (Fst.map f)) := by
          rw [← Functor.map_comp]
      _ = Ps.hom.app ((mt).obj w₁) ≫
            Ams.map (Fst.map ((mt).map f) ≫ Pt.hom.app w₂) := by
          rw [← hM_t]
      _ = Ps.hom.app ((mt).obj w₁) ≫
            (Ams.map (Fst.map ((mt).map f)) ≫ Ams.map (Pt.hom.app w₂)) := by
          rw [Functor.map_comp]
      _ = (Ps.hom.app ((mt).obj w₁) ≫ Ams.map (Fst.map ((mt).map f))) ≫
            Ams.map (Pt.hom.app w₂) := by
          rw [← Category.assoc]
      _ = (Fst.map ((ms).map ((mt).map f)) ≫ Ps.hom.app ((mt).obj w₂)) ≫
            Ams.map (Pt.hom.app w₂) := by
          rw [← hM_s]
      _ = Fst.map ((ms).map ((mt).map f)) ≫
            (Ps.hom.app ((mt).obj w₂) ≫ Ams.map (Pt.hom.app w₂)) := by
          rw [Category.assoc]
  apply (cancel_mono (Ps.hom.app ((mt).obj w₂) ≫ Ams.map (Pt.hom.app w₂))).1
  calc Fst.map ((mst).map f ≫ c₂) ≫
        (Ps.hom.app ((mt).obj w₂) ≫ Ams.map (Pt.hom.app w₂))
      = Fst.map ((mst).map f) ≫ (Pst.hom.app w₂ ≫ Aas.hom.app (Fst.obj w₂)) := by
        rw [Functor.map_comp,
          Category.assoc (Fst.map ((mst).map f)) (Fst.map c₂)
            (Ps.hom.app ((mt).obj w₂) ≫ Ams.map (Pt.hom.app w₂)), hTwo₂]
    _ = Pst.hom.app w₁ ≫ (Amst.map (Fst.map f) ≫ Aas.hom.app (Fst.obj w₂)) := by
        rw [← Category.assoc, hM_st, Category.assoc]
    _ = Pst.hom.app w₁ ≫
          (Aas.hom.app (Fst.obj w₁) ≫ Ams.map (Amt.map (Fst.map f))) := by
        rw [hA]
    _ = (Pst.hom.app w₁ ≫ Aas.hom.app (Fst.obj w₁)) ≫
          Ams.map (Amt.map (Fst.map f)) := by
        rw [← Category.assoc]
    _ = (Fst.map c₁ ≫ Ps.hom.app ((mt).obj w₁) ≫ Ams.map (Pt.hom.app w₁)) ≫
          Ams.map (Amt.map (Fst.map f)) := by
        rw [← hTwo₁]
    _ = Fst.map c₁ ≫ (Ps.hom.app ((mt).obj w₁) ≫ Ams.map (Pt.hom.app w₁) ≫
          Ams.map (Amt.map (Fst.map f))) := by
        rw [Category.assoc (Fst.map c₁)
              (Ps.hom.app ((mt).obj w₁) ≫ Ams.map (Pt.hom.app w₁))
              (Ams.map (Amt.map (Fst.map f))),
            Category.assoc (Ps.hom.app ((mt).obj w₁)) (Ams.map (Pt.hom.app w₁))
              (Ams.map (Amt.map (Fst.map f)))]
    _ = Fst.map c₁ ≫ (Fst.map ((ms).map ((mt).map f)) ≫
          (Ps.hom.app ((mt).obj w₂) ≫ Ams.map (Pt.hom.app w₂))) := by
        rw [hSuffix]
    _ = Fst.map (c₁ ≫ ((mt ⋙ ms).map f)) ≫
          (Ps.hom.app ((mt).obj w₂) ≫ Ams.map (Pt.hom.app w₂)) := by
        rw [← Category.assoc, ← Functor.map_comp, Functor.comp_map]

set_option backward.isDefEq.respectTransparency false in
/-- Second-projection naturality from the over compatibilities, over abstract functors,
assuming the composite over map at the codomain object is monic. -/
private theorem pullbackAssocNaturalitySecond
    {C₁ C₃ : Type*} [CategoryTheory.Category C₁] [CategoryTheory.Category C₃]
    (mst mt ms : C₁ ⥤ C₁) (Q : C₁ ⥤ C₃)
    (Os : ∀ z : C₁, Q.obj ((ms).obj z) ⟶ Q.obj z)
    (Ot : ∀ z : C₁, Q.obj ((mt).obj z) ⟶ Q.obj z)
    (Ost : ∀ z : C₁, Q.obj ((mst).obj z) ⟶ Q.obj z)
    {w₁ w₂ : C₁} (f : w₁ ⟶ w₂)
    (c₁ : (mst).obj w₁ ⟶ ((mt ⋙ ms).obj w₁))
    (c₂ : (mst).obj w₂ ⟶ ((mt ⋙ ms).obj w₂))
    (hOver₁ : Q.map c₁ ≫ Os ((mt).obj w₁) ≫ Ot w₁ = Ost w₁)
    (hOver₂ : Q.map c₂ ≫ Os ((mt).obj w₂) ≫ Ot w₂ = Ost w₂)
    (hRawSt : ∀ {a b : C₁} (ψ : a ⟶ b), Q.map ((mst).map ψ) ≫ Ost b = Ost a ≫ Q.map ψ)
    (hRawt : ∀ {a b : C₁} (ψ : a ⟶ b), Q.map ((mt).map ψ) ≫ Ot b = Ot a ≫ Q.map ψ)
    (hRaws : ∀ {a b : C₁} (ψ : a ⟶ b), Q.map ((ms).map ψ) ≫ Os b = Os a ≫ Q.map ψ)
    (hMono : Mono (Os ((mt).obj w₂) ≫ Ot w₂)) :
    Q.map ((mst).map f ≫ c₂) = Q.map (c₁ ≫ ((mt ⋙ ms).map f)) := by
  haveI := hMono
  apply (cancel_mono (Os ((mt).obj w₂) ≫ Ot w₂)).1
  calc Q.map ((mst).map f ≫ c₂) ≫ (Os ((mt).obj w₂) ≫ Ot w₂)
      = Q.map ((mst).map f) ≫ Ost w₂ := by
        rw [Functor.map_comp,
          Category.assoc (Q.map ((mst).map f)) (Q.map c₂)
            (Os ((mt).obj w₂) ≫ Ot w₂), hOver₂]
    _ = Ost w₁ ≫ Q.map f := hRawSt f
    _ = (Q.map c₁ ≫ Os ((mt).obj w₁) ≫ Ot w₁) ≫ Q.map f :=
        congrArg (· ≫ Q.map f) hOver₁.symm
    _ = Q.map c₁ ≫ Os ((mt).obj w₁) ≫ (Q.map ((mt).map f) ≫ Ot w₂) := by
        rw [Category.assoc (Q.map c₁) (Os ((mt).obj w₁) ≫ Ot w₁) (Q.map f),
          Category.assoc (Os ((mt).obj w₁)) (Ot w₁) (Q.map f), ← hRawt f]
    _ = Q.map c₁ ≫ (Os ((mt).obj w₁) ≫ Q.map ((mt).map f)) ≫ Ot w₂ := by
        rw [← Category.assoc (Os ((mt).obj w₁)) (Q.map ((mt).map f)) (Ot w₂)]
    _ = Q.map c₁ ≫ (Q.map ((ms).map ((mt).map f)) ≫ Os ((mt).obj w₂)) ≫ Ot w₂ := by
        rw [← hRaws ((mt).map f)]
    _ = Q.map (c₁ ≫ ((mt ⋙ ms).map f)) ≫ (Os ((mt).obj w₂) ≫ Ot w₂) := by
        rw [Category.assoc (Q.map ((ms).map ((mt).map f))) (Os ((mt).obj w₂)) (Ot w₂),
          ← Category.assoc (Q.map c₁) (Q.map ((ms).map ((mt).map f)))
            (Os ((mt).obj w₂) ≫ Ot w₂),
          ← Functor.map_comp, Functor.comp_map]



set_option backward.isDefEq.respectTransparency false in
/-- First-projection naturality at concrete pullback data, via the abstract lemma. -/
private theorem pullbackAssocNaturalityFirstAt
    {S : Scheme.{u}} {X Y Z : StackInGroupoids.{u}}
    {q : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {p : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    (A : PointedContractingA1Action X Z q p)
    (g : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (pY : Y.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor)
    (gOver : g ≫ p ≅ pY) (T : Scheme.{u}) (s t : Γ(T, ⊤))
    {w₁ w₂ : (twoFibreProductStack q g).toSchPseudofunctor.obj ⟨op T⟩} (f : w₁ ⟶ w₂) :
    let W := twoFibreProductStack q g
    let qY := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g
    let maps := A.pullbackMaps g pY gOver
    let first := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q g
    let m := fun (T : Scheme.{u}) (s : Γ(T, ⊤)) =>
      scalarSectionOnTest (S := S) (X := Y) (Z := W) qY pY T s ⋙ atTest(maps.2.1, T)
    ∀ (mProj : ∀ (T : Scheme.{u}) (s : Γ(T, ⊤)),
        m T s ⋙ atTest(first, T) ≅ atTest(first, T) ⋙ A.m T s)
      (c₁ : (m T (s * t)).obj w₁ ⟶ ((m T t ⋙ m T s).obj w₁))
      (c₂ : (m T (s * t)).obj w₂ ⟶ ((m T t ⋙ m T s).obj w₂))
      (hTwo₁ : atTest(first, T).map c₁ ≫ (mProj T s).hom.app ((m T t).obj w₁) ≫
          (A.m T s).map ((mProj T t).hom.app w₁) =
        (mProj T (s * t)).hom.app w₁ ≫ (A.assocIso T s t).hom.app w₁.fst)
      (hTwo₂ : atTest(first, T).map c₂ ≫ (mProj T s).hom.app ((m T t).obj w₂) ≫
          (A.m T s).map ((mProj T t).hom.app w₂) =
        (mProj T (s * t)).hom.app w₂ ≫ (A.assocIso T s t).hom.app w₂.fst),
    atTest(first, T).map ((m T (s * t)).map f ≫ c₂) =
      atTest(first, T).map (c₁ ≫ ((m T t) ⋙ (m T s)).map f) := by
  intro W qY maps first m mProj c₁ c₂ hTwo₁ hTwo₂
  exact pullbackAssocNaturalityFirst (mProj T (s * t)) (mProj T s) (mProj T t)
    (A.assocIso T s t) f c₁ c₂ hTwo₁ hTwo₂


set_option backward.isDefEq.respectTransparency false in
/-- Second-projection naturality at concrete pullback data, via the abstract lemma. -/
private theorem pullbackAssocNaturalitySecondAt
    {S : Scheme.{u}} {X Y Z : StackInGroupoids.{u}}
    {q : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {p : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    (A : PointedContractingA1Action X Z q p)
    (g : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (pY : Y.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor)
    (gOver : g ≫ p ≅ pY) (T : Scheme.{u}) (s t : Γ(T, ⊤))
    {w₁ w₂ : (twoFibreProductStack q g).toSchPseudofunctor.obj ⟨op T⟩} (f : w₁ ⟶ w₂) :
    let W := twoFibreProductStack q g
    let qY := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g
    let maps := A.pullbackMaps g pY gOver
    let m := fun (T : Scheme.{u}) (s : Γ(T, ⊤)) =>
      scalarSectionOnTest (S := S) (X := Y) (Z := W) qY pY T s ⋙ atTest(maps.2.1, T)
    ∀ (c₁ : (m T (s * t)).obj w₁ ⟶ ((m T t ⋙ m T s).obj w₁))
      (c₂ : (m T (s * t)).obj w₂ ⟶ ((m T t ⋙ m T s).obj w₂))
      (hOver₁ : atTest(qY, T).map c₁ ≫ over(T, s, (m T t).obj w₁) ≫ over(T, t, w₁) =
        over(T, s * t, w₁))
      (hOver₂ : atTest(qY, T).map c₂ ≫ over(T, s, (m T t).obj w₂) ≫ over(T, t, w₂) =
        over(T, s * t, w₂))
      (hOverRaw : ∀ (s : Γ(T, ⊤))
          {a b : (twoFibreProductStack q g).toSchPseudofunctor.obj ⟨op T⟩} (ψ : a ⟶ b),
          atTest(qY, T).map ((m T s).map ψ) ≫ over(T, s, b) =
        over(T, s, a) ≫ atTest(qY, T).map ψ),
    atTest(qY, T).map ((m T (s * t)).map f ≫ c₂) =
      atTest(qY, T).map (c₁ ≫ ((m T t) ⋙ (m T s)).map f) := by
  intro W qY maps m c₁ c₂ hOver₁ hOver₂ hOverRaw
  exact pullbackAssocNaturalitySecond (m T (s * t)) (m T t) (m T s) (atTest(qY, T))
    (fun z => over(T, s, z)) (fun z => over(T, t, z)) (fun z => over(T, s * t, z)) f
    c₁ c₂ hOver₁ hOver₂ (fun ψ => hOverRaw (s * t) ψ) (fun ψ => hOverRaw t ψ)
    (fun ψ => hOverRaw s ψ) inferInstance

set_option backward.isDefEq.respectTransparency false in
/-- Naturality of the pullback over-comparison at a variable morphism. -/
private theorem pullbackAssocOverRaw
    {S : Scheme.{u}} {X Y Z : StackInGroupoids.{u}}
    {q : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {p : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    (A : PointedContractingA1Action X Z q p)
    (g : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (pY : Y.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor)
    (gOver : g ≫ p ≅ pY) (T : Scheme.{u}) (s : Γ(T, ⊤))
    {a b : (twoFibreProductStack q g).toSchPseudofunctor.obj ⟨op T⟩} (ψ : a ⟶ b) :
    let W := twoFibreProductStack q g
    let qY := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g
    let maps := A.pullbackMaps g pY gOver
    let m := fun (T : Scheme.{u}) (s : Γ(T, ⊤)) =>
      scalarSectionOnTest (S := S) (X := Y) (Z := W) qY pY T s ⋙ atTest(maps.2.1, T)
    atTest(qY, T).map ((m T s).map ψ) ≫ over(T, s, b) =
      over(T, s, a) ≫ atTest(qY, T).map ψ := by
  intro W qY maps m
  simpa [over, scalarOverAt, m, qY,
    TauCeti.Stack.twoFiberProduct.snd,
    scalarSectionOnTest,
    CategoricalPullback.π₂_map] using
    (maps.2.2.hom.as.app ⟨op T⟩).toNatTrans.naturality
      ((scalarSectionOnTest (S := S) (X := Y) (Z := W) qY pY T s).map ψ)


set_option backward.isDefEq.respectTransparency false in
/-- Assemble the two projection equations into the naturality equation. -/
private theorem pullbackAssocNaturalityAssembly
    {S : Scheme.{u}} {X Y Z : StackInGroupoids.{u}}
    {q : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {p : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    (A : PointedContractingA1Action X Z q p)
    (g : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (pY : Y.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor)
    (gOver : g ≫ p ≅ pY) (T : Scheme.{u}) (s t : Γ(T, ⊤))
    {w₁ w₂ : (twoFibreProductStack q g).toSchPseudofunctor.obj ⟨op T⟩} (f : w₁ ⟶ w₂) :
    let W := twoFibreProductStack q g
    let qY := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g
    let maps := A.pullbackMaps g pY gOver
    let first := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q g
    let m := fun (T : Scheme.{u}) (s : Γ(T, ⊤)) =>
      scalarSectionOnTest (S := S) (X := Y) (Z := W) qY pY T s ⋙ atTest(maps.2.1, T)
    ∀ (c₁ : (m T (s * t)).obj w₁ ⟶ ((m T t ⋙ m T s).obj w₁))
      (c₂ : (m T (s * t)).obj w₂ ⟶ ((m T t ⋙ m T s).obj w₂))
      (hF : atTest(first, T).map ((m T (s * t)).map f ≫ c₂) =
        atTest(first, T).map (c₁ ≫ ((m T t) ⋙ (m T s)).map f))
      (hS : atTest(qY, T).map ((m T (s * t)).map f ≫ c₂) =
        atTest(qY, T).map (c₁ ≫ ((m T t) ⋙ (m T s)).map f)),
    (m T (s * t)).map f ≫ c₂ = c₁ ≫ ((m T t) ⋙ (m T s)).map f := by
  intro W qY maps first m c₁ c₂ hF hS
  apply CategoricalPullback.hom_ext
  · exact hF
  · exact hS

set_option backward.isDefEq.respectTransparency false in
/-- Package coherent objectwise multiplication comparisons as natural isomorphisms. -/
@[blueprint "pointed_contracting_a1_action_pullback_pointwise_assoc_naturality"]
theorem PointedContractingA1Action.pullbackPointwiseAssocNaturality
    {S : Scheme.{u}} {X Y Z : StackInGroupoids.{u}}
    {q : Z.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {p : X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor}
    (A : PointedContractingA1Action X Z q p)
    (g : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (pY : Y.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor)
    (gOver : g ≫ p ≅ pY) :
    let W := twoFibreProductStack q g
    let qY := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q g
    let D := actionDomain Y W qY pY
    let line := HodgeAtoms.schemeStackMap (AffineSpace PUnit.{u + 1} S ↘ S)
    let proj := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} line pY) qY
    let maps := A.pullbackMaps g pY gOver
    let first := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q g
    let m := fun (T : Scheme.{u}) (s : Γ(T, ⊤)) =>
      scalarSectionOnTest (S := S) (X := Y) (Z := W) qY pY T s ⋙ atTest(maps.2.1, T)
    ∀ (mProj : ∀ (T : Scheme.{u}) (s : Γ(T, ⊤)),
        m T s ⋙ atTest(first, T) ≅ atTest(first, T) ⋙ A.m T s)
      (component : ∀ (T : Scheme.{u}) (s t : Γ(T, ⊤)) (w : fibre(W, T)),
        (m T (s * t)).obj w ≅ ((m T t) ⋙ (m T s)).obj w),
    (∀ (T : Scheme.{u}) (s t : Γ(T, ⊤)) (z : fibre(W, T)),
      atTest(qY, T).map ((component T s t z).hom) ≫
        over(T, s, (m T t).obj z) ≫ over(T, t, z) = over(T, s * t, z)) →
    (∀ (T : Scheme.{u}) (s t : Γ(T, ⊤)) (w : fibre(W, T)),
      atTest(first, T).map ((component T s t w).hom) ≫
        (mProj T s).hom.app ((m T t).obj w) ≫
        (A.m T s).map ((mProj T t).hom.app w) =
        (mProj T (s * t)).hom.app w ≫ (A.assocIso T s t).hom.app w.fst) →
    ∃ (assocIso : ∀ (T : Scheme.{u}) (s t : Γ(T, ⊤)),
        m T (s * t) ≅ m T t ⋙ m T s),
      ∀ (T : Scheme.{u}) (s t : Γ(T, ⊤)) (w : fibre(W, T)),
        (assocIso T s t).hom.app w = (component T s t w).hom := fun mProj component hOver hTwo =>
    ⟨fun T s t => NatIso.ofComponents (fun w => component T s t w) (by
      intro w₁ w₂ f
      exact pullbackAssocNaturalityAssembly A g pY gOver T s t f
        (component T s t w₁).hom (component T s t w₂).hom
        (pullbackAssocNaturalityFirstAt A g pY gOver T s t f mProj
          (component T s t w₁).hom (component T s t w₂).hom
          (hTwo T s t w₁) (hTwo T s t w₂))
        (pullbackAssocNaturalitySecondAt A g pY gOver T s t f
          (component T s t w₁).hom (component T s t w₂).hom
          (hOver T s t w₁) (hOver T s t w₂)
          (fun s {a b} ψ => pullbackAssocOverRaw A g pY gOver T s ψ))),
    fun T s t w => by rfl⟩

end HodgeAtoms.Cones
