module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.relation_roof
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.relation_class

public section
open CategoryTheory Opposite HomologicalComplex CochainComplex CochainComplex.mappingCone
namespace HodgeAtoms.Stack
universe w

variable {C : Type w} [SmallCategory C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{w}}
    [HasSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {A B X Y Z : CochainComplex (SheafOfModules.{w} R) ℤ}

/-- The common resolution realizing the normalized relation isomorphism preserves both middle inclusions and realizes the homology isomorphism in degree minus one. -/
theorem exists_towerRelationRoof
    {S : ShortComplex (CochainComplex (SheafOfModules.{w} R) ℤ)}
    (hS : S.ShortExact) (u : X ⟶ Y) (i : A ≅ S.X₁) (e : X ≅ A)
    (b : S.X₂ ⟶ Y) (r : S.X₃ ⟶ Z) [QuasiIso b] [QuasiIso r]
    {f g : A ⟶ Y} (H : Homotopy f g)
    (hf : f = i.hom ≫ S.f ≫ b) (hg : u = e.hom ≫ g) :
    let T := mappingCone (-u)
    ∃ j : ∀ n, Z.homology n ≅ T.homology n,
    (∃ (W : CochainComplex (SheafOfModules.{w} R) ℤ) (q : W ⟶ Z) (t : W ⟶ T)
        (l : S.X₂ ⟶ W), QuasiIso q ∧ QuasiIso t ∧ l ≫ q = S.g ≫ r ∧
        l ≫ t = b ≫ inr (-u) ∧ homologyMap q (-1) ≫ (j (-1)).hom = homologyMap t (-1)) ∧
    ∀ (V : C) (x : (A.X 0).val.obj (op V)) (y : (S.X₂.X (-1)).val.obj (op V))
      (z : (Z.homology (-1)).val.obj (op V)),
      (S.X₂.d (-1) 0).val.app (op V) y =
        (S.f.f 0).val.app (op V) ((i.hom.f 0).val.app (op V) x) →
      (Y.pOpcycles (-1)).val.app (op V) ((H.hom 0 (-1)).val.app (op V) x) =
        (Y.pOpcycles (-1)).val.app (op V) ((b.f (-1)).val.app (op V) y) →
      ((S.g ≫ r).f (-1) ≫ Z.pOpcycles (-1)).val.app (op V) y =
        (Z.homologyι (-1)).val.app (op V) z →
      ((j (-1)).hom ≫ T.homologyι (-1)).val.app (op V) z =
        (e.inv.f 0 ≫ (inl (-u)).v 0 (-1) rfl ≫ T.pOpcycles (-1)).val.app (op V) x := by
  intro T
  obtain ⟨q, t, hq, ht, eq, et, ql, qr, tl, tr⟩ := exists_coneRelationRoofWithInclusion hS u i e b r H hf hg
  let v := i.hom ≫ S.f
  let j (n : ℤ) := (asIso (homologyMap q n)).symm ≪≫ asIso (homologyMap t n)
  refine ⟨j, ⟨_, q, t, inr v, hq, ht, eq, et, by simp [j]⟩, ?_⟩
  intro V x y z hy hc hz
  have hy' : (S.X₂.d (-1) 0).val.app (op V) y = (v.f 0).val.app (op V) x := hy
  have hx : (A.d 0 1).val.app (op V) x = 0 := by
    have := hS.mono_f
    have hv : Mono v := by unfold v; infer_instance
    let ev := SheafOfModules.evaluation.{w} R (op V)
    have inj : Function.Injective ((v.f 1).val.app (op V)) :=
      (ModuleCat.mono_iff_injective (ev.map (v.f 1))).mp inferInstance
    apply inj
    rw [map_zero]
    have eq := congrArg (fun p => p.val.app (op V) x) (v.comm 0 1)
    have zero := congrArg (fun p => p.val.app (op V) y) (S.X₂.d_comp_d (-1) 0 1)
    exact eq.symm.trans ((congrArg ((S.X₂.d 0 1).val.app (op V)) hy'.symm).trans zero)
  obtain ⟨w, hw, hw'⟩ := coneRelation_class v u q t (e.inv.f 0) b (S.g ≫ r)
    (H.hom 0 (-1)) ql qr tl tr V x y hx hy' hc
  have he : (homologyMap q (-1)).val.app (op V) w = z := by
    let ev := SheafOfModules.evaluation.{w} R (op V)
    have inj : Function.Injective ((Z.homologyι (-1)).val.app (op V)) :=
      (ModuleCat.mono_iff_injective (ev.map (Z.homologyι (-1)))).mp inferInstance
    exact inj (hw.trans hz)
  have hj : homologyMap q (-1) ≫ (j (-1)).hom ≫ T.homologyι (-1) =
      homologyMap t (-1) ≫ T.homologyι (-1) := by
    simp [j]
  rw [← he]
  exact (congrArg (fun p => p.val.app (op V) w) hj).trans hw'

/-- The tower quotient and the cone of the negative transfer have
isomorphic homology in every degree. A lifted relation is sent to the
positive shifted generator when its homotopy correction cancels. -/
theorem exists_towerRelationClass
    {S : ShortComplex (CochainComplex (SheafOfModules.{w} R) ℤ)}
    (hS : S.ShortExact) (u : X ⟶ Y) (i : A ≅ S.X₁) (e : X ≅ A)
    (b : S.X₂ ⟶ Y) (r : S.X₃ ⟶ Z) [QuasiIso b] [QuasiIso r]
    {f g : A ⟶ Y} (H : Homotopy f g)
    (hf : f = i.hom ≫ S.f ≫ b) (hg : u = e.hom ≫ g) :
    let T := mappingCone (-u)
    ∃ j : ∀ n, Z.homology n ≅ T.homology n,
    ∀ (V : C) (x : (A.X 0).val.obj (op V)) (y : (S.X₂.X (-1)).val.obj (op V))
      (z : (Z.homology (-1)).val.obj (op V)),
      (S.X₂.d (-1) 0).val.app (op V) y =
        (S.f.f 0).val.app (op V) ((i.hom.f 0).val.app (op V) x) →
      (Y.pOpcycles (-1)).val.app (op V) ((H.hom 0 (-1)).val.app (op V) x) =
        (Y.pOpcycles (-1)).val.app (op V) ((b.f (-1)).val.app (op V) y) →
      ((S.g ≫ r).f (-1) ≫ Z.pOpcycles (-1)).val.app (op V) y =
        (Z.homologyι (-1)).val.app (op V) z →
      ((j (-1)).hom ≫ T.homologyι (-1)).val.app (op V) z =
        (e.inv.f 0 ≫ (inl (-u)).v 0 (-1) rfl ≫ T.pOpcycles (-1)).val.app (op V) x := by
  intro T
  obtain ⟨j, _, hj⟩ := exists_towerRelationRoof hS u i e b r H hf hg
  exact ⟨j, hj⟩
end HodgeAtoms.Stack
