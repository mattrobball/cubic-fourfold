module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.double_to_cone
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.kernel_value
public section
open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite
open CochainComplex CochainComplex.mappingCone
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack

/-- The differential of a shifted generator splits into the first
component and a term factoring through the smaller cone differential. -/
theorem coneGenerator_differential_eq {E : Type*} [Category* E] [Abelian E]
    {X Y G : CochainComplex E ℤ} (p : X ⟶ G) (u : X ⟶ Y) (hz : IsZero (X.X 1)) :
    let φ := biprod.lift p u
    let H := mappingCone φ
    let T := mappingCone u
    let K := H.truncGE (-1)
    let π := H.πTruncGE (-1)
    ∃ r : T.X 0 ⟶ K.X 0,
      (inl φ).v 0 (-1) rfl ≫ π.f (-1) ≫ K.d (-1) 0 =
        p.f 0 ≫ (biprod.inl : G ⟶ G ⊞ Y).f 0 ≫ (inr φ).f 0 ≫ π.f 0 +
        (inl u).v 0 (-1) rfl ≫ T.pOpcycles (-1) ≫ T.fromOpcycles (-1) 0 ≫ r := by
  intro φ H T K π
  refine ⟨(snd u).v 0 0 rfl ≫ (biprod.inr : Y ⟶ G ⊞ Y).f 0 ≫ (inr φ).f 0 ≫ π.f 0, ?_⟩
  have h : φ.f 0 = p.f 0 ≫ (biprod.inl : G ⟶ G ⊞ Y).f 0 +
      u.f 0 ≫ (biprod.inr : Y ⟶ G ⊞ Y).f 0 := by
    have eq : φ = p ≫ biprod.inl + u ≫ biprod.inr := by
      ext <;> simp [φ, Preadditive.add_comp]
    exact congrArg (fun t => t.f 0) eq
  rw [π.comm, p_fromOpcycles_assoc, inl_v_d_assoc φ 0 (-1) 1 rfl rfl,
    inl_v_d_assoc u 0 (-1) 1 rfl rfl, hz.eq_of_tgt (X.d 0 1) 0, h]
  simp [Preadditive.add_comp]

universe w

/-- A normalized presentation on local generators gives a two-term
quasi-isomorphism to the truncated cone, with both prescribed components. -/
theorem exists_doubleConeOfGenerators
    {C : Type w} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {A B : Sheaf J CommRingCat.{w}} (φ : A ⟶ B)
    {M G : SheafOfModules.{w} (ringCatSheaf B)}
    (i : cotangentKernelInQuotientRing φ ≅ M) (d : M ⟶ G)
    {X Y : CochainComplex (SheafOfModules.{w} (ringCatSheaf B)) ℤ}
    (p : X ⟶ (CochainComplex.singleFunctor _ 0).obj G) (u : X ⟶ Y)
    (hx : IsZero (X.X 1)) (hT : ∀ n, 0 < n → IsZero ((mappingCone u).X n))
    (ht : IsZero ((mappingCone u).homology 0)) (k : M ≅ (mappingCone u).homology (-1)) :
    let ψ := (sheafCompose J (forget₂ CommRingCat RingCat.{w})).map φ ≫
      (Functor.sheafPushforwardContinuousId RingCat.{w} J).inv.app (ringCatSheaf B)
    letI : (PresheafOfModules.pushforward.{w} (F := 𝟭 C) ψ.hom).IsRightAdjoint :=
      PresheafOfModules.instIsRightAdjointPushforward _
    letI : (SheafOfModules.pushforward.{w} (F := 𝟭 C) ψ).IsRightAdjoint :=
      SheafOfModules.instIsRightAdjointPushforward _
    let η := (SheafOfModules.pullbackPushforwardAdjunction.{w} (F := 𝟭 C) ψ).unit.app
      (cotangentKernelInSourceRing φ)
    let G0 := (CochainComplex.singleFunctor _ 0).obj G
    let a := singleObjXSelf (ComplexShape.up ℤ) 0 G
    let f := biprod.lift p u
    let H := mappingCone f
    let T := mappingCone u
    let K := H.truncGE (-1)
    let π := H.πTruncGE (-1)
    let g := a.inv ≫ (biprod.inl : G0 ⟶ G0 ⊞ Y).f 0 ≫ (inr f).f 0 ≫ π.f 0
    let h : (ComplexShape.up ℤ).Rel (-1) 0 := rfl
    ∀ (ξ : ∀ V : C, (cotangentKernelInSourceRing φ).val.obj (op V) → (X.X 0).val.obj (op V)),
      (∀ (V : C) (s : (cotangentKernelInSourceRing φ).val.obj (op V)),
        let z := i.hom.val.app (op V) (η.val.app (op V) s)
        ((k.hom ≫ T.homologyι (-1)).val.app (op V)) z =
          ((inl u).v 0 (-1) rfl ≫ T.pOpcycles (-1)).val.app (op V) (ξ V s) ∧
        (p.f 0 ≫ a.hom).val.app (op V) (ξ V s) = d.val.app (op V) z) →
      ∃ j : double d h ⟶ K, QuasiIso j ∧
        (doubleXIso₁ d h (by decide)).inv ≫ j.f 0 = g ∧
        ∀ (V : C) (s : (cotangentKernelInSourceRing φ).val.obj (op V)),
          ((doubleXIso₀ d h).inv ≫ j.f (-1)).val.app (op V)
            (i.hom.val.app (op V) (η.val.app (op V) s)) =
          ((inl f).v 0 (-1) rfl ≫ π.f (-1)).val.app (op V) (ξ V s) := by
  intro ψ
  let : (PresheafOfModules.pushforward.{w} (F := 𝟭 C) ψ.hom).IsRightAdjoint :=
    PresheafOfModules.instIsRightAdjointPushforward _
  let : (SheafOfModules.pushforward.{w} (F := 𝟭 C) ψ).IsRightAdjoint :=
    SheafOfModules.instIsRightAdjointPushforward _
  intro η G0 a f H T K π g h ξ hv
  obtain ⟨m, e, hm, he, hj⟩ := exists_doubleToConeTruncation d p u hT ht k
  let b := (inl f).v 0 (-1) rfl ≫ π.f (-1)
  have hb : b ≫ e.hom = (inl u).v 0 (-1) rfl ≫ T.pOpcycles (-1) := by
    unfold b; rw [Category.assoc, he]
  have hv' (V : C) (s : (cotangentKernelInSourceRing φ).val.obj (op V)) :
      m.val.app (op V) (i.hom.val.app (op V) (η.val.app (op V) s)) =
        b.val.app (op V) (ξ V s) := by
    apply Function.LeftInverse.injective (g := e.inv.val.app (op V)) (f := e.hom.val.app (op V))
      (fun x => congrArg (fun t => t.val.app (op V) x) e.hom_inv_id)
    change (m ≫ e.hom).val.app (op V) _ = (b ≫ e.hom).val.app (op V) _
    rw [hm, hb]
    exact (hv V s).1
  obtain ⟨r, hr⟩ := coneGenerator_differential_eq p u hx
  have eq : b ≫ K.d (-1) 0 = (p.f 0 ≫ a.hom) ≫ g +
      ((inl u).v 0 (-1) rfl ≫ T.pOpcycles (-1)) ≫ T.fromOpcycles (-1) 0 ≫ r := by
    simpa only [b, g, Category.assoc, Iso.hom_inv_id_assoc] using hr
  have comm : m ≫ K.d (-1) 0 = d ≫ g := by
    apply conormalKernelGenerators_ext φ i
    intro V s
    let z := i.hom.val.app (op V) (η.val.app (op V) s)
    refine (congrArg ((K.d (-1) 0).val.app (op V)) (hv' V s)).trans ?_
    refine (congrArg (fun t => t.val.app (op V) (ξ V s)) eq).trans ?_
    have hw : (k.hom ≫ T.homologyι (-1)) ≫ T.fromOpcycles (-1) 0 ≫ r = 0 := by simp
    have hz : (T.fromOpcycles (-1) 0 ≫ r).val.app (op V)
        (((inl u).v 0 (-1) rfl ≫ T.pOpcycles (-1)).val.app (op V) (ξ V s)) = 0 := by
      rw [← (hv V s).1]
      exact congrArg (fun t => t.val.app (op V) z) hw
    exact (congrArg₂ (· + ·) (congrArg (g.val.app (op V)) (hv V s).2) hz).trans (add_zero _)
  obtain ⟨j, hq, h₀, h₁⟩ := hj comm
  refine ⟨j, hq, h₁, ?_⟩
  rw [h₀]
  exact hv'
end HodgeAtoms.Stack
